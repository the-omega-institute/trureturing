/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0495To0500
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

namespace ScoreK4From0495To0500

private def code495 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 3, 0, 5].get⟩
private def adj495 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 10, 14], [2, 3], [2, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness495 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 2), (3, 2), (6, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled495 : Vector Nat 15 := #v[0, 26, 94, 48, 106, 94, 66, 10, 2, 14, 31, 13, 4, 13, 31]
private def vertices495 : Vector code495.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code495.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code495.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code495.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code495.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code495.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code495.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code495.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code495.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code495.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code495.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code495.extra 4))⟩]
private def edges495 : List (code495.Vertex × code495.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code495.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code495.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code495.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code495.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code495.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code495.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code495.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code495.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code495.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code495.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code495.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code495.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code495.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code495.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code495.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code495.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code495.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code495.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code495.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code495.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code495.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code495.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw495 : bfsCheck 15 (adjData adj495) (witnessData witness495) = true :=
  Eq.refl true
private theorem scoresRaw495 : scoresCheck 15 2 (witnessData witness495) scaled495.toList = true :=
  Eq.refl true
private theorem marginRaw495 : marginCheck 15 (adjData adj495) scaled495.toList = true :=
  Eq.refl true
private theorem increasingRaw495 : increasing (vertices495.toList.map (vertexKey code495)) = true :=
  Eq.refl true
private theorem edgesRaw495 : ((orderedEdges code495) == edges495) = true :=
  Eq.refl true
private theorem adjRaw495 :
    ((predecessorsFrom code495 vertices495 edges495).toList == adj495.toList) = true :=
  Eq.refl true

private theorem adjChecked495 :
    (letI := codeOrder code495; indexedPredecessors code495.graph) = adj495 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code495 vertices495 increasingRaw495,
    beq_iff_eq.mp edgesRaw495]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw495)

private theorem strict495 :
    4 * codeD code495 < (Fintype.card code495.Vertex - 6) * codeC code495 :=
  MostafaFinal.strict_of_compact code495 adj495 witness495 scaled495 2
    adjChecked495.symm bfsRaw495 scoresRaw495 marginRaw495

private theorem decoded495 : decodeKey 4 [19, 288, 291, 560, 821] = some code495 := by
  have hserial : serialCode code495 = [19, 288, 291, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code495 (by decide) (by decide +kernel)

private def code496 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 3, 1, 4].get⟩
private def adj496 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 10], [10, 11, 14], [2, 3], [2, 8], [7, 9], [4, 8], [4, 5], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness496 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (2, 1), (6, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (2, 1), (6, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled496 : Vector Nat 15 := #v[0, 13, 47, 24, 53, 41, 33, 5, 1, 7, 45, 11, 1, 1, 11]
private def vertices496 : Vector code496.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code496.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code496.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code496.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code496.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code496.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code496.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code496.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code496.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code496.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code496.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code496.extra 4))⟩]
private def edges496 : List (code496.Vertex × code496.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code496.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code496.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code496.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code496.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code496.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code496.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code496.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code496.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code496.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code496.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code496.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code496.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code496.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code496.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code496.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code496.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code496.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code496.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code496.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code496.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code496.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code496.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw496 : bfsCheck 15 (adjData adj496) (witnessData witness496) = true :=
  Eq.refl true
private theorem scoresRaw496 : scoresCheck 15 1 (witnessData witness496) scaled496.toList = true :=
  Eq.refl true
private theorem marginRaw496 : marginCheck 15 (adjData adj496) scaled496.toList = true :=
  Eq.refl true
private theorem increasingRaw496 : increasing (vertices496.toList.map (vertexKey code496)) = true :=
  Eq.refl true
private theorem edgesRaw496 : ((orderedEdges code496) == edges496) = true :=
  Eq.refl true
private theorem adjRaw496 :
    ((predecessorsFrom code496 vertices496 edges496).toList == adj496.toList) = true :=
  Eq.refl true

private theorem adjChecked496 :
    (letI := codeOrder code496; indexedPredecessors code496.graph) = adj496 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code496 vertices496 increasingRaw496,
    beq_iff_eq.mp edgesRaw496]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw496)

private theorem strict496 :
    4 * codeD code496 < (Fintype.card code496.Vertex - 6) * codeC code496 :=
  MostafaFinal.strict_of_compact code496 adj496 witness496 scaled496 1
    adjChecked496.symm bfsRaw496 scoresRaw496 marginRaw496

private theorem decoded496 : decodeKey 4 [19, 288, 291, 561, 820] = some code496 := by
  have hserial : serialCode code496 = [19, 288, 291, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code496 (by decide) (by decide +kernel)

private def code497 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 3, 2, 3].get⟩
private def adj497 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 10], [11, 12, 14], [2, 3], [2, 8], [7, 9], [4, 8], [4, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness497 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (8, 1), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (7, 1), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (6, 1), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (0, 1), (5, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (5, 1), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (1, 1), (6, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (5, 2), (2, 2), (7, 2), (7, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (1, 1), (6, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled497 : Vector Nat 15 := #v[0, 26, 94, 48, 106, 67, 66, 10, 2, 14, 90, 80, 12, 1, 12]
private def vertices497 : Vector code497.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code497.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code497.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code497.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code497.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code497.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code497.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code497.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code497.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code497.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code497.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code497.extra 4))⟩]
private def edges497 : List (code497.Vertex × code497.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code497.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code497.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code497.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code497.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code497.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code497.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code497.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code497.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code497.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code497.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code497.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code497.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code497.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code497.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code497.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code497.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code497.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code497.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code497.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code497.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code497.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code497.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw497 : bfsCheck 15 (adjData adj497) (witnessData witness497) = true :=
  Eq.refl true
private theorem scoresRaw497 : scoresCheck 15 2 (witnessData witness497) scaled497.toList = true :=
  Eq.refl true
private theorem marginRaw497 : marginCheck 15 (adjData adj497) scaled497.toList = true :=
  Eq.refl true
private theorem increasingRaw497 : increasing (vertices497.toList.map (vertexKey code497)) = true :=
  Eq.refl true
private theorem edgesRaw497 : ((orderedEdges code497) == edges497) = true :=
  Eq.refl true
private theorem adjRaw497 :
    ((predecessorsFrom code497 vertices497 edges497).toList == adj497.toList) = true :=
  Eq.refl true

private theorem adjChecked497 :
    (letI := codeOrder code497; indexedPredecessors code497.graph) = adj497 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code497 vertices497 increasingRaw497,
    beq_iff_eq.mp edgesRaw497]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw497)

private theorem strict497 :
    4 * codeD code497 < (Fintype.card code497.Vertex - 6) * codeC code497 :=
  MostafaFinal.strict_of_compact code497 adj497 witness497 scaled497 2
    adjChecked497.symm bfsRaw497 scoresRaw497 marginRaw497

private theorem decoded497 : decodeKey 4 [19, 288, 291, 562, 819] = some code497 := by
  have hserial : serialCode code497 = [19, 288, 291, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code497 (by decide) (by decide +kernel)

private def code498 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 4, 0, 4].get⟩
private def adj498 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 10], [4, 11, 14], [2, 3], [2, 8], [7, 9], [8, 10], [4, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness498 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled498 : Vector Nat 15 := #v[0, 26, 99, 48, 106, 82, 66, 21, 8, 9, 23, 22, 2, 2, 22]
private def vertices498 : Vector code498.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code498.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code498.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code498.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code498.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code498.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code498.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code498.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code498.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code498.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code498.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code498.extra 4))⟩]
private def edges498 : List (code498.Vertex × code498.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code498.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code498.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code498.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code498.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code498.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code498.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code498.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code498.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code498.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code498.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code498.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code498.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code498.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code498.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code498.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code498.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code498.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code498.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code498.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code498.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code498.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code498.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw498 : bfsCheck 15 (adjData adj498) (witnessData witness498) = true :=
  Eq.refl true
private theorem scoresRaw498 : scoresCheck 15 2 (witnessData witness498) scaled498.toList = true :=
  Eq.refl true
private theorem marginRaw498 : marginCheck 15 (adjData adj498) scaled498.toList = true :=
  Eq.refl true
private theorem increasingRaw498 : increasing (vertices498.toList.map (vertexKey code498)) = true :=
  Eq.refl true
private theorem edgesRaw498 : ((orderedEdges code498) == edges498) = true :=
  Eq.refl true
private theorem adjRaw498 :
    ((predecessorsFrom code498 vertices498 edges498).toList == adj498.toList) = true :=
  Eq.refl true

private theorem adjChecked498 :
    (letI := codeOrder code498; indexedPredecessors code498.graph) = adj498 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code498 vertices498 increasingRaw498,
    beq_iff_eq.mp edgesRaw498]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw498)

private theorem strict498 :
    4 * codeD code498 < (Fintype.card code498.Vertex - 6) * codeC code498 :=
  MostafaFinal.strict_of_compact code498 adj498 witness498 scaled498 2
    adjChecked498.symm bfsRaw498 scoresRaw498 marginRaw498

private theorem decoded498 : decodeKey 4 [19, 288, 292, 560, 820] = some code498 := by
  have hserial : serialCode code498 = [19, 288, 292, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code498 (by decide) (by decide +kernel)

private def code499 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 4, 1, 3].get⟩
private def adj499 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 10, 11], [11, 12, 14], [2, 3], [2, 8], [7, 9], [8, 10], [4, 9], [4, 5], [5, 13], [12, 14], [5, 13]]
private def witness499 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 2), (2, 2), (6, 2), (6, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled499 : Vector Nat 15 := #v[0, 52, 198, 96, 212, 134, 132, 42, 16, 18, 46, 160, 24, 2, 24]
private def vertices499 : Vector code499.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code499.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code499.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code499.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code499.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code499.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code499.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code499.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code499.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code499.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code499.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code499.extra 4))⟩]
private def edges499 : List (code499.Vertex × code499.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code499.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code499.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code499.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code499.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code499.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code499.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code499.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code499.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code499.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code499.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code499.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code499.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code499.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code499.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code499.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code499.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code499.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code499.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code499.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code499.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code499.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code499.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw499 : bfsCheck 15 (adjData adj499) (witnessData witness499) = true :=
  Eq.refl true
private theorem scoresRaw499 : scoresCheck 15 4 (witnessData witness499) scaled499.toList = true :=
  Eq.refl true
private theorem marginRaw499 : marginCheck 15 (adjData adj499) scaled499.toList = true :=
  Eq.refl true
private theorem increasingRaw499 : increasing (vertices499.toList.map (vertexKey code499)) = true :=
  Eq.refl true
private theorem edgesRaw499 : ((orderedEdges code499) == edges499) = true :=
  Eq.refl true
private theorem adjRaw499 :
    ((predecessorsFrom code499 vertices499 edges499).toList == adj499.toList) = true :=
  Eq.refl true

private theorem adjChecked499 :
    (letI := codeOrder code499; indexedPredecessors code499.graph) = adj499 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code499 vertices499 increasingRaw499,
    beq_iff_eq.mp edgesRaw499]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw499)

private theorem strict499 :
    4 * codeD code499 < (Fintype.card code499.Vertex - 6) * codeC code499 :=
  MostafaFinal.strict_of_compact code499 adj499 witness499 scaled499 4
    adjChecked499.symm bfsRaw499 scoresRaw499 marginRaw499

private theorem decoded499 : decodeKey 4 [19, 288, 292, 561, 819] = some code499 := by
  have hserial : serialCode code499 = [19, 288, 292, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code499 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [19, 288, 291, 560, 821],
  [19, 288, 291, 561, 820],
  [19, 288, 291, 562, 819],
  [19, 288, 292, 560, 820],
  [19, 288, 292, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code495, code496, code497, code498, code499] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded495, decoded496, decoded497, decoded498, decoded499]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict495
  · exact strict496
  · exact strict497
  · exact strict498
  · exact strict499

end ScoreK4From0495To0500
