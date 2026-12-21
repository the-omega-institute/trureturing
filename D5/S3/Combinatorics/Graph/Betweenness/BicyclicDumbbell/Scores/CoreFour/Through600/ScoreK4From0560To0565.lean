/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0560To0565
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

namespace ScoreK4From0560To0565

private def code560 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 3, 4].get⟩
private def adj560 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 9, 12], [2, 4], [3, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness560 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled560 : Vector Nat 13 := #v[0, 22, 88, 55, 66, 70, 10, 1, 10, 18, 2, 2, 18]
private def vertices560 : Vector code560.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code560.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code560.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code560.extra 4))⟩]
private def edges560 : List (code560.Vertex × code560.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code560.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code560.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code560.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code560.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code560.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code560.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code560.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw560 : bfsCheck 13 (adjData adj560) (witnessData witness560) = true :=
  Eq.refl true
private theorem scoresRaw560 : scoresCheck 13 2 (witnessData witness560) scaled560.toList = true :=
  Eq.refl true
private theorem marginRaw560 : marginCheck 13 (adjData adj560) scaled560.toList = true :=
  Eq.refl true
private theorem increasingRaw560 : increasing (vertices560.toList.map (vertexKey code560)) = true :=
  Eq.refl true
private theorem edgesRaw560 : ((orderedEdges code560) == edges560) = true :=
  Eq.refl true
private theorem adjRaw560 :
    ((predecessorsFrom code560 vertices560 edges560).toList == adj560.toList) = true :=
  Eq.refl true

private theorem adjChecked560 :
    (letI := codeOrder code560; indexedPredecessors code560.graph) = adj560 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code560 vertices560 increasingRaw560,
    beq_iff_eq.mp edgesRaw560]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw560)

private theorem strict560 :
    4 * codeD code560 < (Fintype.card code560.Vertex - 6) * codeC code560 :=
  MostafaFinal.strict_of_compact code560 adj560 witness560 scaled560 2
    adjChecked560.symm bfsRaw560 scoresRaw560 marginRaw560

private theorem decoded560 : decodeKey 4 [17, 288, 305, 547, 820] = some code560 := by
  have hserial : serialCode code560 = [17, 288, 305, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code560 (by decide) (by decide +kernel)

private def code561 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 4, 3].get⟩
private def adj561 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 9], [5, 10, 12], [2, 4], [3, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [4, 11]]
private def witness561 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled561 : Vector Nat 13 := #v[0, 22, 90, 66, 55, 64, 18, 2, 2, 18, 10, 1, 10]
private def vertices561 : Vector code561.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code561.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code561.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code561.extra 4))⟩]
private def edges561 : List (code561.Vertex × code561.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code561.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code561.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code561.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code561.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code561.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code561.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code561.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw561 : bfsCheck 13 (adjData adj561) (witnessData witness561) = true :=
  Eq.refl true
private theorem scoresRaw561 : scoresCheck 13 2 (witnessData witness561) scaled561.toList = true :=
  Eq.refl true
private theorem marginRaw561 : marginCheck 13 (adjData adj561) scaled561.toList = true :=
  Eq.refl true
private theorem increasingRaw561 : increasing (vertices561.toList.map (vertexKey code561)) = true :=
  Eq.refl true
private theorem edgesRaw561 : ((orderedEdges code561) == edges561) = true :=
  Eq.refl true
private theorem adjRaw561 :
    ((predecessorsFrom code561 vertices561 edges561).toList == adj561.toList) = true :=
  Eq.refl true

private theorem adjChecked561 :
    (letI := codeOrder code561; indexedPredecessors code561.graph) = adj561 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code561 vertices561 increasingRaw561,
    beq_iff_eq.mp edgesRaw561]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw561)

private theorem strict561 :
    4 * codeD code561 < (Fintype.card code561.Vertex - 6) * codeC code561 :=
  MostafaFinal.strict_of_compact code561 adj561 witness561 scaled561 2
    adjChecked561.symm bfsRaw561 scoresRaw561 marginRaw561

private theorem decoded561 : decodeKey 4 [17, 288, 305, 548, 819] = some code561 := by
  have hserial : serialCode code561 = [17, 288, 305, 548, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code561 (by decide) (by decide +kernel)

private def code562 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 2, 3, 3].get⟩
private def adj562 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 10, 12], [2, 6], [4, 5], [3, 8], [7, 9], [3, 8], [4, 11], [10, 12], [4, 11]]
private def witness562 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled562 : Vector Nat 13 := #v[0, 44, 176, 110, 110, 140, 128, 20, 2, 20, 20, 2, 20]
private def vertices562 : Vector code562.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code562.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code562.extra 4))⟩]
private def edges562 : List (code562.Vertex × code562.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code562.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code562.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code562.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code562.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code562.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code562.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code562.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code562.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code562.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code562.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw562 : bfsCheck 13 (adjData adj562) (witnessData witness562) = true :=
  Eq.refl true
private theorem scoresRaw562 : scoresCheck 13 4 (witnessData witness562) scaled562.toList = true :=
  Eq.refl true
private theorem marginRaw562 : marginCheck 13 (adjData adj562) scaled562.toList = true :=
  Eq.refl true
private theorem increasingRaw562 : increasing (vertices562.toList.map (vertexKey code562)) = true :=
  Eq.refl true
private theorem edgesRaw562 : ((orderedEdges code562) == edges562) = true :=
  Eq.refl true
private theorem adjRaw562 :
    ((predecessorsFrom code562 vertices562 edges562).toList == adj562.toList) = true :=
  Eq.refl true

private theorem adjChecked562 :
    (letI := codeOrder code562; indexedPredecessors code562.graph) = adj562 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code562 vertices562 increasingRaw562,
    beq_iff_eq.mp edgesRaw562]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw562)

private theorem strict562 :
    4 * codeD code562 < (Fintype.card code562.Vertex - 6) * codeC code562 :=
  MostafaFinal.strict_of_compact code562 adj562 witness562 scaled562 4
    adjChecked562.symm bfsRaw562 scoresRaw562 marginRaw562

private theorem decoded562 : decodeKey 4 [17, 288, 306, 547, 819] = some code562 := by
  have hserial : serialCode code562 = [17, 288, 306, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code562 (by decide) (by decide +kernel)

private def code563 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 1, 3, 3].get⟩
private def adj563 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 10, 12], [2, 5], [3, 8], [7, 9], [3, 8], [5, 11], [10, 12], [5, 11]]
private def witness563 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (6, 2), (5, 2), (2, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled563 : Vector Nat 13 := #v[0, 44, 180, 110, 128, 110, 128, 20, 2, 20, 20, 2, 20]
private def vertices563 : Vector code563.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code563.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code563.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code563.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code563.extra 4))⟩]
private def edges563 : List (code563.Vertex × code563.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code563.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code563.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code563.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code563.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code563.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code563.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code563.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code563.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code563.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code563.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code563.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code563.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw563 : bfsCheck 13 (adjData adj563) (witnessData witness563) = true :=
  Eq.refl true
private theorem scoresRaw563 : scoresCheck 13 4 (witnessData witness563) scaled563.toList = true :=
  Eq.refl true
private theorem marginRaw563 : marginCheck 13 (adjData adj563) scaled563.toList = true :=
  Eq.refl true
private theorem increasingRaw563 : increasing (vertices563.toList.map (vertexKey code563)) = true :=
  Eq.refl true
private theorem edgesRaw563 : ((orderedEdges code563) == edges563) = true :=
  Eq.refl true
private theorem adjRaw563 :
    ((predecessorsFrom code563 vertices563 edges563).toList == adj563.toList) = true :=
  Eq.refl true

private theorem adjChecked563 :
    (letI := codeOrder code563; indexedPredecessors code563.graph) = adj563 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code563 vertices563 increasingRaw563,
    beq_iff_eq.mp edgesRaw563]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw563)

private theorem strict563 :
    4 * codeD code563 < (Fintype.card code563.Vertex - 6) * codeC code563 :=
  MostafaFinal.strict_of_compact code563 adj563 witness563 scaled563 4
    adjChecked563.symm bfsRaw563 scoresRaw563 marginRaw563

private theorem decoded563 : decodeKey 4 [17, 289, 305, 547, 819] = some code563 := by
  have hserial : serialCode code563 = [17, 289, 305, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code563 (by decide) (by decide +kernel)

private def code564 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 0, 3, 4].get⟩
private def adj564 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 9, 12], [4, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [5, 11]]
private def witness564 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled564 : Vector Nat 13 := #v[0, 22, 94, 40, 55, 66, 10, 1, 10, 18, 2, 2, 18]
private def vertices564 : Vector code564.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code564.extra 4))⟩]
private def edges564 : List (code564.Vertex × code564.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code564.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code564.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code564.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code564.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code564.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw564 : bfsCheck 13 (adjData adj564) (witnessData witness564) = true :=
  Eq.refl true
private theorem scoresRaw564 : scoresCheck 13 2 (witnessData witness564) scaled564.toList = true :=
  Eq.refl true
private theorem marginRaw564 : marginCheck 13 (adjData adj564) scaled564.toList = true :=
  Eq.refl true
private theorem increasingRaw564 : increasing (vertices564.toList.map (vertexKey code564)) = true :=
  Eq.refl true
private theorem edgesRaw564 : ((orderedEdges code564) == edges564) = true :=
  Eq.refl true
private theorem adjRaw564 :
    ((predecessorsFrom code564 vertices564 edges564).toList == adj564.toList) = true :=
  Eq.refl true

private theorem adjChecked564 :
    (letI := codeOrder code564; indexedPredecessors code564.graph) = adj564 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code564 vertices564 increasingRaw564,
    beq_iff_eq.mp edgesRaw564]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw564)

private theorem strict564 :
    4 * codeD code564 < (Fintype.card code564.Vertex - 6) * codeC code564 :=
  MostafaFinal.strict_of_compact code564 adj564 witness564 scaled564 2
    adjChecked564.symm bfsRaw564 scoresRaw564 marginRaw564

private theorem decoded564 : decodeKey 4 [18, 288, 304, 547, 820] = some code564 := by
  have hserial : serialCode code564 = [18, 288, 304, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code564 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 305, 547, 820],
  [17, 288, 305, 548, 819],
  [17, 288, 306, 547, 819],
  [17, 289, 305, 547, 819],
  [18, 288, 304, 547, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code560, code561, code562, code563, code564] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded560, decoded561, decoded562, decoded563, decoded564]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict560
  · exact strict561
  · exact strict562
  · exact strict563
  · exact strict564

end ScoreK4From0560To0565
