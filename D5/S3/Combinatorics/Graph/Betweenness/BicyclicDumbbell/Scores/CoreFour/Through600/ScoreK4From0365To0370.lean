/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0365To0370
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

namespace ScoreK4From0365To0370

private def code365 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 3, 4].get⟩
private def adj365 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [10, 11, 14], [1, 6], [5, 7], [2, 6], [2, 9], [8, 10], [4, 9], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness365 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (7, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (2, 1), (9, 2), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (2, 1), (9, 2), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled365 : Vector Nat 15 := #v[0, 38, 101, 47, 82, 7, 13, 28, 98, 96, 90, 22, 2, 2, 22]
private def vertices365 : Vector code365.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code365.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code365.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code365.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code365.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code365.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code365.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code365.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code365.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code365.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code365.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code365.extra 4))⟩]
private def edges365 : List (code365.Vertex × code365.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code365.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code365.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code365.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code365.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code365.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code365.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code365.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code365.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code365.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code365.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code365.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code365.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code365.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code365.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code365.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code365.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code365.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code365.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code365.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code365.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code365.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code365.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw365 : bfsCheck 15 (adjData adj365) (witnessData witness365) = true :=
  Eq.refl true
private theorem scoresRaw365 : scoresCheck 15 2 (witnessData witness365) scaled365.toList = true :=
  Eq.refl true
private theorem marginRaw365 : marginCheck 15 (adjData adj365) scaled365.toList = true :=
  Eq.refl true
private theorem increasingRaw365 : increasing (vertices365.toList.map (vertexKey code365)) = true :=
  Eq.refl true
private theorem edgesRaw365 : ((orderedEdges code365) == edges365) = true :=
  Eq.refl true
private theorem adjRaw365 :
    ((predecessorsFrom code365 vertices365 edges365).toList == adj365.toList) = true :=
  Eq.refl true

private theorem adjChecked365 :
    (letI := codeOrder code365; indexedPredecessors code365.graph) = adj365 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code365 vertices365 increasingRaw365,
    beq_iff_eq.mp edgesRaw365]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw365)

private theorem strict365 :
    4 * codeD code365 < (Fintype.card code365.Vertex - 6) * codeC code365 :=
  MostafaFinal.strict_of_compact code365 adj365 witness365 scaled365 2
    adjChecked365.symm bfsRaw365 scoresRaw365 marginRaw365

private theorem decoded365 : decodeKey 4 [16, 289, 291, 563, 820] = some code365 := by
  have hserial : serialCode code365 = [16, 289, 291, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code365 (by decide) (by decide +kernel)

private def code366 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 4, 3].get⟩
private def adj366 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [11, 12, 14], [1, 6], [5, 7], [2, 6], [2, 9], [8, 10], [9, 11], [4, 10], [4, 13], [12, 14], [4, 13]]
private def witness366 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (8, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (7, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (0, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (8, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (7, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (6, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (1, 1), (9, 2), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (2, 2), (10, 4), (9, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (1, 1), (9, 2), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled366 : Vector Nat 15 := #v[0, 76, 202, 94, 134, 14, 26, 56, 196, 192, 180, 160, 24, 2, 24]
private def vertices366 : Vector code366.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code366.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code366.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code366.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code366.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code366.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code366.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code366.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code366.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code366.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code366.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code366.extra 4))⟩]
private def edges366 : List (code366.Vertex × code366.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code366.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code366.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code366.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code366.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code366.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code366.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code366.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code366.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code366.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code366.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code366.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code366.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code366.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code366.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code366.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code366.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code366.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code366.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code366.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code366.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code366.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code366.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw366 : bfsCheck 15 (adjData adj366) (witnessData witness366) = true :=
  Eq.refl true
private theorem scoresRaw366 : scoresCheck 15 4 (witnessData witness366) scaled366.toList = true :=
  Eq.refl true
private theorem marginRaw366 : marginCheck 15 (adjData adj366) scaled366.toList = true :=
  Eq.refl true
private theorem increasingRaw366 : increasing (vertices366.toList.map (vertexKey code366)) = true :=
  Eq.refl true
private theorem edgesRaw366 : ((orderedEdges code366) == edges366) = true :=
  Eq.refl true
private theorem adjRaw366 :
    ((predecessorsFrom code366 vertices366 edges366).toList == adj366.toList) = true :=
  Eq.refl true

private theorem adjChecked366 :
    (letI := codeOrder code366; indexedPredecessors code366.graph) = adj366 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code366 vertices366 increasingRaw366,
    beq_iff_eq.mp edgesRaw366]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw366)

private theorem strict366 :
    4 * codeD code366 < (Fintype.card code366.Vertex - 6) * codeC code366 :=
  MostafaFinal.strict_of_compact code366 adj366 witness366 scaled366 4
    adjChecked366.symm bfsRaw366 scoresRaw366 marginRaw366

private theorem decoded366 : decodeKey 4 [16, 289, 291, 564, 819] = some code366 := by
  have hserial : serialCode code366 = [16, 289, 291, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code366 (by decide) (by decide +kernel)

private def code367 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 0, 6].get⟩
private def adj367 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 9, 14], [1, 6], [5, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness367 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (7, 1), (7, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled367 : Vector Nat 15 := #v[0, 23, 53, 26, 51, 5, 4, 10, 17, 19, 11, 3, 3, 11, 19]
private def vertices367 : Vector code367.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code367.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code367.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code367.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code367.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code367.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code367.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code367.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code367.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code367.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code367.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code367.extra 4))⟩]
private def edges367 : List (code367.Vertex × code367.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code367.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code367.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code367.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code367.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code367.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code367.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code367.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code367.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code367.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code367.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code367.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code367.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code367.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code367.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code367.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code367.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code367.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code367.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code367.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code367.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code367.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code367.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw367 : bfsCheck 15 (adjData adj367) (witnessData witness367) = true :=
  Eq.refl true
private theorem scoresRaw367 : scoresCheck 15 1 (witnessData witness367) scaled367.toList = true :=
  Eq.refl true
private theorem marginRaw367 : marginCheck 15 (adjData adj367) scaled367.toList = true :=
  Eq.refl true
private theorem increasingRaw367 : increasing (vertices367.toList.map (vertexKey code367)) = true :=
  Eq.refl true
private theorem edgesRaw367 : ((orderedEdges code367) == edges367) = true :=
  Eq.refl true
private theorem adjRaw367 :
    ((predecessorsFrom code367 vertices367 edges367).toList == adj367.toList) = true :=
  Eq.refl true

private theorem adjChecked367 :
    (letI := codeOrder code367; indexedPredecessors code367.graph) = adj367 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code367 vertices367 increasingRaw367,
    beq_iff_eq.mp edgesRaw367]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw367)

private theorem strict367 :
    4 * codeD code367 < (Fintype.card code367.Vertex - 6) * codeC code367 :=
  MostafaFinal.strict_of_compact code367 adj367 witness367 scaled367 1
    adjChecked367.symm bfsRaw367 scoresRaw367 marginRaw367

private theorem decoded367 : decodeKey 4 [16, 289, 292, 560, 822] = some code367 := by
  have hserial : serialCode code367 = [16, 289, 292, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code367 (by decide) (by decide +kernel)

private def code368 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 1, 5].get⟩
private def adj368 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [9, 10, 14], [1, 6], [5, 7], [6, 8], [2, 7], [2, 4], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness368 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (8, 2), (8, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled368 : Vector Nat 15 := #v[0, 46, 106, 52, 94, 10, 8, 20, 34, 96, 31, 13, 4, 13, 31]
private def vertices368 : Vector code368.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code368.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code368.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code368.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code368.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code368.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code368.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code368.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code368.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code368.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code368.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code368.extra 4))⟩]
private def edges368 : List (code368.Vertex × code368.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code368.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code368.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code368.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code368.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code368.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code368.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code368.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code368.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code368.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code368.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code368.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code368.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code368.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code368.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code368.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code368.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code368.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code368.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code368.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code368.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code368.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code368.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw368 : bfsCheck 15 (adjData adj368) (witnessData witness368) = true :=
  Eq.refl true
private theorem scoresRaw368 : scoresCheck 15 2 (witnessData witness368) scaled368.toList = true :=
  Eq.refl true
private theorem marginRaw368 : marginCheck 15 (adjData adj368) scaled368.toList = true :=
  Eq.refl true
private theorem increasingRaw368 : increasing (vertices368.toList.map (vertexKey code368)) = true :=
  Eq.refl true
private theorem edgesRaw368 : ((orderedEdges code368) == edges368) = true :=
  Eq.refl true
private theorem adjRaw368 :
    ((predecessorsFrom code368 vertices368 edges368).toList == adj368.toList) = true :=
  Eq.refl true

private theorem adjChecked368 :
    (letI := codeOrder code368; indexedPredecessors code368.graph) = adj368 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code368 vertices368 increasingRaw368,
    beq_iff_eq.mp edgesRaw368]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw368)

private theorem strict368 :
    4 * codeD code368 < (Fintype.card code368.Vertex - 6) * codeC code368 :=
  MostafaFinal.strict_of_compact code368 adj368 witness368 scaled368 2
    adjChecked368.symm bfsRaw368 scoresRaw368 marginRaw368

private theorem decoded368 : decodeKey 4 [16, 289, 292, 561, 821] = some code368 := by
  have hserial : serialCode code368 = [16, 289, 292, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code368 (by decide) (by decide +kernel)

private def code369 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 2, 4].get⟩
private def adj369 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [10, 11, 14], [1, 6], [5, 7], [6, 8], [2, 7], [2, 10], [4, 9], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness369 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (8, 1), (8, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (8, 1), (8, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled369 : Vector Nat 15 := #v[0, 23, 53, 26, 41, 5, 4, 10, 17, 48, 45, 11, 1, 1, 11]
private def vertices369 : Vector code369.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code369.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code369.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code369.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code369.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code369.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code369.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code369.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code369.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code369.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code369.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code369.extra 4))⟩]
private def edges369 : List (code369.Vertex × code369.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code369.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code369.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code369.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code369.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code369.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code369.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code369.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code369.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code369.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code369.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code369.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code369.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code369.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code369.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code369.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code369.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code369.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code369.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code369.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code369.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code369.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code369.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw369 : bfsCheck 15 (adjData adj369) (witnessData witness369) = true :=
  Eq.refl true
private theorem scoresRaw369 : scoresCheck 15 1 (witnessData witness369) scaled369.toList = true :=
  Eq.refl true
private theorem marginRaw369 : marginCheck 15 (adjData adj369) scaled369.toList = true :=
  Eq.refl true
private theorem increasingRaw369 : increasing (vertices369.toList.map (vertexKey code369)) = true :=
  Eq.refl true
private theorem edgesRaw369 : ((orderedEdges code369) == edges369) = true :=
  Eq.refl true
private theorem adjRaw369 :
    ((predecessorsFrom code369 vertices369 edges369).toList == adj369.toList) = true :=
  Eq.refl true

private theorem adjChecked369 :
    (letI := codeOrder code369; indexedPredecessors code369.graph) = adj369 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code369 vertices369 increasingRaw369,
    beq_iff_eq.mp edgesRaw369]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw369)

private theorem strict369 :
    4 * codeD code369 < (Fintype.card code369.Vertex - 6) * codeC code369 :=
  MostafaFinal.strict_of_compact code369 adj369 witness369 scaled369 1
    adjChecked369.symm bfsRaw369 scoresRaw369 marginRaw369

private theorem decoded369 : decodeKey 4 [16, 289, 292, 562, 820] = some code369 := by
  have hserial : serialCode code369 = [16, 289, 292, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code369 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 291, 563, 820],
  [16, 289, 291, 564, 819],
  [16, 289, 292, 560, 822],
  [16, 289, 292, 561, 821],
  [16, 289, 292, 562, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code365, code366, code367, code368, code369] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded365, decoded366, decoded367, decoded368, decoded369]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict365
  · exact strict366
  · exact strict367
  · exact strict368
  · exact strict369

end ScoreK4From0365To0370
