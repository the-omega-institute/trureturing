/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0270To0275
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

namespace ScoreK4From0270To0275

private def code270 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 0, 5].get⟩
private def adj270 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 8], [2, 6], [3, 9, 13], [3, 4], [2, 8], [3, 7], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness270 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (7, 4), (4, 2), (6, 2), (3, 2), (5, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled270 : Vector Nat 14 := #v[0, 48, 96, 176, 56, 168, 72, 56, 72, 56, 24, 8, 24, 56]
private def vertices270 : Vector code270.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code270.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code270.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code270.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code270.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code270.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code270.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code270.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code270.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code270.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code270.extra 4))⟩]
private def edges270 : List (code270.Vertex × code270.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code270.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code270.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code270.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code270.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code270.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code270.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code270.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code270.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code270.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code270.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code270.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code270.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code270.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code270.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code270.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code270.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code270.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code270.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code270.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code270.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw270 : bfsCheck 14 (adjData adj270) (witnessData witness270) = true :=
  Eq.refl true
private theorem scoresRaw270 : scoresCheck 14 4 (witnessData witness270) scaled270.toList = true :=
  Eq.refl true
private theorem marginRaw270 : marginCheck 14 (adjData adj270) scaled270.toList = true :=
  Eq.refl true
private theorem increasingRaw270 : increasing (vertices270.toList.map (vertexKey code270)) = true :=
  Eq.refl true
private theorem edgesRaw270 : ((orderedEdges code270) == edges270) = true :=
  Eq.refl true
private theorem adjRaw270 :
    ((predecessorsFrom code270 vertices270 edges270).toList == adj270.toList) = true :=
  Eq.refl true

private theorem adjChecked270 :
    (letI := codeOrder code270; indexedPredecessors code270.graph) = adj270 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code270 vertices270 increasingRaw270,
    beq_iff_eq.mp edgesRaw270]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw270)

private theorem strict270 :
    4 * codeD code270 < (Fintype.card code270.Vertex - 6) * codeC code270 :=
  MostafaFinal.strict_of_compact code270 adj270 witness270 scaled270 4
    adjChecked270.symm bfsRaw270 scoresRaw270 marginRaw270

private theorem decoded270 : decodeKey 4 [17, 290, 290, 560, 821] = some code270 := by
  have hserial : serialCode code270 = [17, 290, 290, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code270 (by decide) (by decide +kernel)

private def code271 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 1, 4].get⟩
private def adj271 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [6, 8, 9], [2, 6], [9, 10, 13], [3, 4], [2, 8], [3, 7], [3, 5], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness271 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled271 : Vector Nat 14 := #v[0, 24, 48, 88, 28, 74, 36, 28, 36, 80, 20, 2, 2, 20]
private def vertices271 : Vector code271.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code271.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code271.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code271.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code271.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code271.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code271.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code271.extra 4))⟩]
private def edges271 : List (code271.Vertex × code271.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code271.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code271.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code271.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code271.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code271.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code271.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code271.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code271.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code271.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code271.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code271.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code271.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code271.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code271.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code271.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code271.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code271.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw271 : bfsCheck 14 (adjData adj271) (witnessData witness271) = true :=
  Eq.refl true
private theorem scoresRaw271 : scoresCheck 14 2 (witnessData witness271) scaled271.toList = true :=
  Eq.refl true
private theorem marginRaw271 : marginCheck 14 (adjData adj271) scaled271.toList = true :=
  Eq.refl true
private theorem increasingRaw271 : increasing (vertices271.toList.map (vertexKey code271)) = true :=
  Eq.refl true
private theorem edgesRaw271 : ((orderedEdges code271) == edges271) = true :=
  Eq.refl true
private theorem adjRaw271 :
    ((predecessorsFrom code271 vertices271 edges271).toList == adj271.toList) = true :=
  Eq.refl true

private theorem adjChecked271 :
    (letI := codeOrder code271; indexedPredecessors code271.graph) = adj271 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code271 vertices271 increasingRaw271,
    beq_iff_eq.mp edgesRaw271]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw271)

private theorem strict271 :
    4 * codeD code271 < (Fintype.card code271.Vertex - 6) * codeC code271 :=
  MostafaFinal.strict_of_compact code271 adj271 witness271 scaled271 2
    adjChecked271.symm bfsRaw271 scoresRaw271 marginRaw271

private theorem decoded271 : decodeKey 4 [17, 290, 290, 561, 820] = some code271 := by
  have hserial : serialCode code271 = [17, 290, 290, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code271 (by decide) (by decide +kernel)

private def code272 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 2, 3].get⟩
private def adj272 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [6, 8, 9], [2, 6], [10, 11, 13], [3, 4], [2, 8], [3, 7], [3, 10], [5, 9], [5, 12], [11, 13], [5, 12]]
private def witness272 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (8, 2), (4, 1), (3, 1), (4, 1), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (7, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (6, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (0, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (8, 4), (5, 2), (7, 2), (2, 2), (6, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled272 : Vector Nat 14 := #v[0, 48, 96, 176, 56, 122, 72, 56, 72, 160, 144, 22, 2, 22]
private def vertices272 : Vector code272.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code272.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code272.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code272.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code272.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code272.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code272.extra 4))⟩]
private def edges272 : List (code272.Vertex × code272.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code272.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code272.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code272.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code272.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code272.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code272.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code272.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code272.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code272.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code272.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code272.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code272.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code272.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code272.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code272.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code272.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw272 : bfsCheck 14 (adjData adj272) (witnessData witness272) = true :=
  Eq.refl true
private theorem scoresRaw272 : scoresCheck 14 4 (witnessData witness272) scaled272.toList = true :=
  Eq.refl true
private theorem marginRaw272 : marginCheck 14 (adjData adj272) scaled272.toList = true :=
  Eq.refl true
private theorem increasingRaw272 : increasing (vertices272.toList.map (vertexKey code272)) = true :=
  Eq.refl true
private theorem edgesRaw272 : ((orderedEdges code272) == edges272) = true :=
  Eq.refl true
private theorem adjRaw272 :
    ((predecessorsFrom code272 vertices272 edges272).toList == adj272.toList) = true :=
  Eq.refl true

private theorem adjChecked272 :
    (letI := codeOrder code272; indexedPredecessors code272.graph) = adj272 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code272 vertices272 increasingRaw272,
    beq_iff_eq.mp edgesRaw272]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw272)

private theorem strict272 :
    4 * codeD code272 < (Fintype.card code272.Vertex - 6) * codeC code272 :=
  MostafaFinal.strict_of_compact code272 adj272 witness272 scaled272 4
    adjChecked272.symm bfsRaw272 scoresRaw272 marginRaw272

private theorem decoded272 : decodeKey 4 [17, 290, 290, 562, 819] = some code272 := by
  have hserial : serialCode code272 = [17, 290, 290, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code272 (by decide) (by decide +kernel)

private def code273 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 3, 0, 4].get⟩
private def adj273 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 10, 13], [3, 4], [2, 8], [7, 9], [3, 8], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness273 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled273 : Vector Nat 14 := #v[0, 12, 25, 43, 22, 37, 25, 7, 10, 13, 10, 1, 1, 10]
private def vertices273 : Vector code273.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code273.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code273.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code273.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code273.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code273.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code273.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code273.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code273.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code273.extra 4))⟩]
private def edges273 : List (code273.Vertex × code273.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code273.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code273.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code273.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code273.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code273.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code273.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code273.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code273.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code273.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code273.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code273.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code273.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code273.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code273.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code273.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code273.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code273.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code273.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code273.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw273 : bfsCheck 14 (adjData adj273) (witnessData witness273) = true :=
  Eq.refl true
private theorem scoresRaw273 : scoresCheck 14 1 (witnessData witness273) scaled273.toList = true :=
  Eq.refl true
private theorem marginRaw273 : marginCheck 14 (adjData adj273) scaled273.toList = true :=
  Eq.refl true
private theorem increasingRaw273 : increasing (vertices273.toList.map (vertexKey code273)) = true :=
  Eq.refl true
private theorem edgesRaw273 : ((orderedEdges code273) == edges273) = true :=
  Eq.refl true
private theorem adjRaw273 :
    ((predecessorsFrom code273 vertices273 edges273).toList == adj273.toList) = true :=
  Eq.refl true

private theorem adjChecked273 :
    (letI := codeOrder code273; indexedPredecessors code273.graph) = adj273 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code273 vertices273 increasingRaw273,
    beq_iff_eq.mp edgesRaw273]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw273)

private theorem strict273 :
    4 * codeD code273 < (Fintype.card code273.Vertex - 6) * codeC code273 :=
  MostafaFinal.strict_of_compact code273 adj273 witness273 scaled273 1
    adjChecked273.symm bfsRaw273 scoresRaw273 marginRaw273

private theorem decoded273 : decodeKey 4 [17, 290, 291, 560, 820] = some code273 := by
  have hserial : serialCode code273 = [17, 290, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code273 (by decide) (by decide +kernel)

private def code274 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 3, 1, 3].get⟩
private def adj274 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 10], [2, 6], [10, 11, 13], [3, 4], [2, 8], [7, 9], [3, 8], [3, 5], [5, 12], [11, 13], [5, 12]]
private def witness274 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (5, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled274 : Vector Nat 14 := #v[0, 24, 50, 86, 44, 61, 50, 14, 20, 26, 72, 11, 1, 11]
private def vertices274 : Vector code274.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code274.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code274.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code274.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code274.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code274.extra 4))⟩]
private def edges274 : List (code274.Vertex × code274.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code274.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code274.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code274.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code274.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code274.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code274.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code274.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code274.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code274.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code274.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code274.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code274.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code274.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code274.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code274.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw274 : bfsCheck 14 (adjData adj274) (witnessData witness274) = true :=
  Eq.refl true
private theorem scoresRaw274 : scoresCheck 14 2 (witnessData witness274) scaled274.toList = true :=
  Eq.refl true
private theorem marginRaw274 : marginCheck 14 (adjData adj274) scaled274.toList = true :=
  Eq.refl true
private theorem increasingRaw274 : increasing (vertices274.toList.map (vertexKey code274)) = true :=
  Eq.refl true
private theorem edgesRaw274 : ((orderedEdges code274) == edges274) = true :=
  Eq.refl true
private theorem adjRaw274 :
    ((predecessorsFrom code274 vertices274 edges274).toList == adj274.toList) = true :=
  Eq.refl true

private theorem adjChecked274 :
    (letI := codeOrder code274; indexedPredecessors code274.graph) = adj274 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code274 vertices274 increasingRaw274,
    beq_iff_eq.mp edgesRaw274]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw274)

private theorem strict274 :
    4 * codeD code274 < (Fintype.card code274.Vertex - 6) * codeC code274 :=
  MostafaFinal.strict_of_compact code274 adj274 witness274 scaled274 2
    adjChecked274.symm bfsRaw274 scoresRaw274 marginRaw274

private theorem decoded274 : decodeKey 4 [17, 290, 291, 561, 819] = some code274 := by
  have hserial : serialCode code274 = [17, 290, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code274 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 290, 290, 560, 821],
  [17, 290, 290, 561, 820],
  [17, 290, 290, 562, 819],
  [17, 290, 291, 560, 820],
  [17, 290, 291, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code270, code271, code272, code273, code274] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded270, decoded271, decoded272, decoded273, decoded274]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict270
  · exact strict271
  · exact strict272
  · exact strict273
  · exact strict274

end ScoreK4From0270To0275
