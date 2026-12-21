/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0210To0215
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

namespace ScoreK4From0210To0215

private def code210 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 4, 4].get⟩
private def adj210 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [9, 10, 13], [1, 2], [2, 7], [6, 8], [7, 9], [4, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness210 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (8, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (7, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (2, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (2, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled210 : Vector Nat 14 := #v[0, 25, 73, 20, 74, 20, 80, 84, 84, 80, 20, 2, 2, 20]
private def vertices210 : Vector code210.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code210.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code210.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code210.extra 4))⟩]
private def edges210 : List (code210.Vertex × code210.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code210.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code210.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code210.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code210.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code210.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code210.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code210.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code210.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw210 : bfsCheck 14 (adjData adj210) (witnessData witness210) = true :=
  Eq.refl true
private theorem scoresRaw210 : scoresCheck 14 2 (witnessData witness210) scaled210.toList = true :=
  Eq.refl true
private theorem marginRaw210 : marginCheck 14 (adjData adj210) scaled210.toList = true :=
  Eq.refl true
private theorem increasingRaw210 : increasing (vertices210.toList.map (vertexKey code210)) = true :=
  Eq.refl true
private theorem edgesRaw210 : ((orderedEdges code210) == edges210) = true :=
  Eq.refl true
private theorem adjRaw210 :
    ((predecessorsFrom code210 vertices210 edges210).toList == adj210.toList) = true :=
  Eq.refl true

private theorem adjChecked210 :
    (letI := codeOrder code210; indexedPredecessors code210.graph) = adj210 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code210 vertices210 increasingRaw210,
    beq_iff_eq.mp edgesRaw210]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw210)

private theorem strict210 :
    4 * codeD code210 < (Fintype.card code210.Vertex - 6) * codeC code210 :=
  MostafaFinal.strict_of_compact code210 adj210 witness210 scaled210 2
    adjChecked210.symm bfsRaw210 scoresRaw210 marginRaw210

private theorem decoded210 : decodeKey 4 [16, 289, 289, 564, 820] = some code210 := by
  have hserial : serialCode code210 = [16, 289, 289, 564, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code210 (by decide) (by decide +kernel)

private def code211 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 5, 3].get⟩
private def adj211 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [10, 11, 13], [1, 2], [2, 7], [6, 8], [7, 9], [8, 10], [4, 9], [4, 12], [11, 13], [4, 12]]
private def witness211 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (9, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (8, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (6, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (7, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (0, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (7, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (5, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (1, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (8, 2), (9, 2), (2, 2), (9, 2), (7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (1, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled211 : Vector Nat 14 := #v[0, 50, 146, 40, 122, 40, 160, 168, 168, 160, 144, 22, 2, 22]
private def vertices211 : Vector code211.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code211.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code211.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code211.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code211.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code211.extra 4))⟩]
private def edges211 : List (code211.Vertex × code211.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code211.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code211.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code211.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code211.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code211.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code211.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code211.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code211.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code211.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code211.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw211 : bfsCheck 14 (adjData adj211) (witnessData witness211) = true :=
  Eq.refl true
private theorem scoresRaw211 : scoresCheck 14 4 (witnessData witness211) scaled211.toList = true :=
  Eq.refl true
private theorem marginRaw211 : marginCheck 14 (adjData adj211) scaled211.toList = true :=
  Eq.refl true
private theorem increasingRaw211 : increasing (vertices211.toList.map (vertexKey code211)) = true :=
  Eq.refl true
private theorem edgesRaw211 : ((orderedEdges code211) == edges211) = true :=
  Eq.refl true
private theorem adjRaw211 :
    ((predecessorsFrom code211 vertices211 edges211).toList == adj211.toList) = true :=
  Eq.refl true

private theorem adjChecked211 :
    (letI := codeOrder code211; indexedPredecessors code211.graph) = adj211 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code211 vertices211 increasingRaw211,
    beq_iff_eq.mp edgesRaw211]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw211)

private theorem strict211 :
    4 * codeD code211 < (Fintype.card code211.Vertex - 6) * codeC code211 :=
  MostafaFinal.strict_of_compact code211 adj211 witness211 scaled211 4
    adjChecked211.symm bfsRaw211 scoresRaw211 marginRaw211

private theorem decoded211 : decodeKey 4 [16, 289, 289, 565, 819] = some code211 := by
  have hserial : serialCode code211 = [16, 289, 289, 565, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code211 (by decide) (by decide +kernel)

private def code212 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 7].get⟩
private def adj212 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 13], [1, 6], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness212 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (7, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled212 : Vector Nat 14 := #v[0, 26, 82, 36, 93, 4, 18, 39, 27, 15, 9, 15, 27, 39]
private def vertices212 : Vector code212.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code212.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code212.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code212.extra 4))⟩]
private def edges212 : List (code212.Vertex × code212.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code212.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code212.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code212.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code212.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code212.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw212 : bfsCheck 14 (adjData adj212) (witnessData witness212) = true :=
  Eq.refl true
private theorem scoresRaw212 : scoresCheck 14 2 (witnessData witness212) scaled212.toList = true :=
  Eq.refl true
private theorem marginRaw212 : marginCheck 14 (adjData adj212) scaled212.toList = true :=
  Eq.refl true
private theorem increasingRaw212 : increasing (vertices212.toList.map (vertexKey code212)) = true :=
  Eq.refl true
private theorem edgesRaw212 : ((orderedEdges code212) == edges212) = true :=
  Eq.refl true
private theorem adjRaw212 :
    ((predecessorsFrom code212 vertices212 edges212).toList == adj212.toList) = true :=
  Eq.refl true

private theorem adjChecked212 :
    (letI := codeOrder code212; indexedPredecessors code212.graph) = adj212 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code212 vertices212 increasingRaw212,
    beq_iff_eq.mp edgesRaw212]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw212)

private theorem strict212 :
    4 * codeD code212 < (Fintype.card code212.Vertex - 6) * codeC code212 :=
  MostafaFinal.strict_of_compact code212 adj212 witness212 scaled212 2
    adjChecked212.symm bfsRaw212 scoresRaw212 marginRaw212

private theorem decoded212 : decodeKey 4 [16, 289, 290, 560, 823] = some code212 := by
  have hserial : serialCode code212 = [16, 289, 290, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code212 (by decide) (by decide +kernel)

private def code213 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 1, 6].get⟩
private def adj213 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [7, 8, 13], [1, 6], [2, 5], [2, 4], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness213 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled213 : Vector Nat 14 := #v[0, 13, 41, 18, 45, 2, 9, 42, 17, 10, 3, 3, 10, 17]
private def vertices213 : Vector code213.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code213.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code213.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code213.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code213.extra 4))⟩]
private def edges213 : List (code213.Vertex × code213.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code213.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code213.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code213.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code213.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code213.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code213.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code213.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw213 : bfsCheck 14 (adjData adj213) (witnessData witness213) = true :=
  Eq.refl true
private theorem scoresRaw213 : scoresCheck 14 1 (witnessData witness213) scaled213.toList = true :=
  Eq.refl true
private theorem marginRaw213 : marginCheck 14 (adjData adj213) scaled213.toList = true :=
  Eq.refl true
private theorem increasingRaw213 : increasing (vertices213.toList.map (vertexKey code213)) = true :=
  Eq.refl true
private theorem edgesRaw213 : ((orderedEdges code213) == edges213) = true :=
  Eq.refl true
private theorem adjRaw213 :
    ((predecessorsFrom code213 vertices213 edges213).toList == adj213.toList) = true :=
  Eq.refl true

private theorem adjChecked213 :
    (letI := codeOrder code213; indexedPredecessors code213.graph) = adj213 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code213 vertices213 increasingRaw213,
    beq_iff_eq.mp edgesRaw213]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw213)

private theorem strict213 :
    4 * codeD code213 < (Fintype.card code213.Vertex - 6) * codeC code213 :=
  MostafaFinal.strict_of_compact code213 adj213 witness213 scaled213 1
    adjChecked213.symm bfsRaw213 scoresRaw213 marginRaw213

private theorem decoded213 : decodeKey 4 [16, 289, 290, 561, 822] = some code213 := by
  have hserial : serialCode code213 = [16, 289, 290, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code213 (by decide) (by decide +kernel)

private def code214 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 2, 5].get⟩
private def adj214 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [8, 9, 13], [1, 6], [2, 5], [2, 8], [4, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness214 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 2), (8, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled214 : Vector Nat 14 := #v[0, 26, 82, 36, 84, 4, 18, 84, 84, 28, 12, 4, 12, 28]
private def vertices214 : Vector code214.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code214.extra 4))⟩]
private def edges214 : List (code214.Vertex × code214.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code214.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code214.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code214.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code214.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code214.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code214.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code214.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code214.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code214.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code214.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw214 : bfsCheck 14 (adjData adj214) (witnessData witness214) = true :=
  Eq.refl true
private theorem scoresRaw214 : scoresCheck 14 2 (witnessData witness214) scaled214.toList = true :=
  Eq.refl true
private theorem marginRaw214 : marginCheck 14 (adjData adj214) scaled214.toList = true :=
  Eq.refl true
private theorem increasingRaw214 : increasing (vertices214.toList.map (vertexKey code214)) = true :=
  Eq.refl true
private theorem edgesRaw214 : ((orderedEdges code214) == edges214) = true :=
  Eq.refl true
private theorem adjRaw214 :
    ((predecessorsFrom code214 vertices214 edges214).toList == adj214.toList) = true :=
  Eq.refl true

private theorem adjChecked214 :
    (letI := codeOrder code214; indexedPredecessors code214.graph) = adj214 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code214 vertices214 increasingRaw214,
    beq_iff_eq.mp edgesRaw214]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw214)

private theorem strict214 :
    4 * codeD code214 < (Fintype.card code214.Vertex - 6) * codeC code214 :=
  MostafaFinal.strict_of_compact code214 adj214 witness214 scaled214 2
    adjChecked214.symm bfsRaw214 scoresRaw214 marginRaw214

private theorem decoded214 : decodeKey 4 [16, 289, 290, 562, 821] = some code214 := by
  have hserial : serialCode code214 = [16, 289, 290, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code214 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 289, 564, 820],
  [16, 289, 289, 565, 819],
  [16, 289, 290, 560, 823],
  [16, 289, 290, 561, 822],
  [16, 289, 290, 562, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code210, code211, code212, code213, code214] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded210, decoded211, decoded212, decoded213, decoded214]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict210
  · exact strict211
  · exact strict212
  · exact strict213
  · exact strict214

end ScoreK4From0210To0215
