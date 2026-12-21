/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0305To0310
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

namespace ScoreK4From0305To0310

private def code305 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 4, 0, 3].get⟩
private def adj305 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 10], [4, 11, 13], [2, 3], [2, 8], [7, 9], [8, 10], [4, 9], [5, 12], [11, 13], [5, 12]]
private def witness305 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (2, 2), (5, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled305 : Vector Nat 14 := #v[0, 48, 176, 88, 176, 122, 120, 40, 16, 16, 40, 22, 2, 22]
private def vertices305 : Vector code305.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code305.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code305.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code305.extra 4))⟩]
private def edges305 : List (code305.Vertex × code305.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code305.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code305.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code305.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code305.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code305.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code305.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code305.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code305.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code305.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code305.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code305.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code305.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code305.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw305 : bfsCheck 14 (adjData adj305) (witnessData witness305) = true :=
  Eq.refl true
private theorem scoresRaw305 : scoresCheck 14 4 (witnessData witness305) scaled305.toList = true :=
  Eq.refl true
private theorem marginRaw305 : marginCheck 14 (adjData adj305) scaled305.toList = true :=
  Eq.refl true
private theorem increasingRaw305 : increasing (vertices305.toList.map (vertexKey code305)) = true :=
  Eq.refl true
private theorem edgesRaw305 : ((orderedEdges code305) == edges305) = true :=
  Eq.refl true
private theorem adjRaw305 :
    ((predecessorsFrom code305 vertices305 edges305).toList == adj305.toList) = true :=
  Eq.refl true

private theorem adjChecked305 :
    (letI := codeOrder code305; indexedPredecessors code305.graph) = adj305 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code305 vertices305 increasingRaw305,
    beq_iff_eq.mp edgesRaw305]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw305)

private theorem strict305 :
    4 * codeD code305 < (Fintype.card code305.Vertex - 6) * codeC code305 :=
  MostafaFinal.strict_of_compact code305 adj305 witness305 scaled305 4
    adjChecked305.symm bfsRaw305 scoresRaw305 marginRaw305

private theorem decoded305 : decodeKey 4 [19, 288, 292, 560, 819] = some code305 := by
  have hserial : serialCode code305 = [19, 288, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code305 (by decide) (by decide +kernel)

private def code306 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 0, 5].get⟩
private def adj306 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 8], [2, 4], [4, 9, 13], [2, 3], [2, 4], [6, 10], [9, 11], [10, 12], [11, 13], [6, 12]]
private def witness306 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (7, 2), (3, 1), (5, 1), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (6, 2), (2, 1), (4, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (5, 2), (1, 1), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 4), (9, 4), (6, 4), (8, 4), (4, 2), (5, 2), (3, 2), (7, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled306 : Vector Nat 14 := #v[0, 48, 146, 88, 170, 70, 168, 120, 70, 56, 24, 8, 24, 56]
private def vertices306 : Vector code306.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code306.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code306.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code306.extra 4))⟩]
private def edges306 : List (code306.Vertex × code306.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code306.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code306.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code306.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code306.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code306.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code306.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code306.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code306.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code306.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code306.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code306.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code306.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw306 : bfsCheck 14 (adjData adj306) (witnessData witness306) = true :=
  Eq.refl true
private theorem scoresRaw306 : scoresCheck 14 4 (witnessData witness306) scaled306.toList = true :=
  Eq.refl true
private theorem marginRaw306 : marginCheck 14 (adjData adj306) scaled306.toList = true :=
  Eq.refl true
private theorem increasingRaw306 : increasing (vertices306.toList.map (vertexKey code306)) = true :=
  Eq.refl true
private theorem edgesRaw306 : ((orderedEdges code306) == edges306) = true :=
  Eq.refl true
private theorem adjRaw306 :
    ((predecessorsFrom code306 vertices306 edges306).toList == adj306.toList) = true :=
  Eq.refl true

private theorem adjChecked306 :
    (letI := codeOrder code306; indexedPredecessors code306.graph) = adj306 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code306 vertices306 increasingRaw306,
    beq_iff_eq.mp edgesRaw306]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw306)

private theorem strict306 :
    4 * codeD code306 < (Fintype.card code306.Vertex - 6) * codeC code306 :=
  MostafaFinal.strict_of_compact code306 adj306 witness306 scaled306 4
    adjChecked306.symm bfsRaw306 scoresRaw306 marginRaw306

private theorem decoded306 : decodeKey 4 [19, 289, 289, 560, 821] = some code306 := by
  have hserial : serialCode code306 = [19, 289, 289, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code306 (by decide) (by decide +kernel)

private def code307 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 1, 4].get⟩
private def adj307 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 8, 9], [2, 4], [9, 10, 13], [2, 3], [2, 4], [4, 6], [6, 11], [10, 12], [11, 13], [6, 12]]
private def witness307 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (8, 2), (3, 1), (5, 1), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (7, 2), (2, 1), (4, 1), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 2), (1, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (6, 2), (1, 1), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (0, 1), (5, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (3, 1), (2, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (1, 1), (6, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (2, 1), (7, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (2, 1), (7, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (1, 1), (6, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled307 : Vector Nat 14 := #v[0, 24, 73, 44, 85, 35, 74, 60, 35, 80, 20, 2, 2, 20]
private def vertices307 : Vector code307.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code307.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code307.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code307.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code307.extra 4))⟩]
private def edges307 : List (code307.Vertex × code307.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code307.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code307.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code307.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code307.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code307.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code307.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code307.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code307.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code307.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code307.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code307.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code307.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code307.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw307 : bfsCheck 14 (adjData adj307) (witnessData witness307) = true :=
  Eq.refl true
private theorem scoresRaw307 : scoresCheck 14 2 (witnessData witness307) scaled307.toList = true :=
  Eq.refl true
private theorem marginRaw307 : marginCheck 14 (adjData adj307) scaled307.toList = true :=
  Eq.refl true
private theorem increasingRaw307 : increasing (vertices307.toList.map (vertexKey code307)) = true :=
  Eq.refl true
private theorem edgesRaw307 : ((orderedEdges code307) == edges307) = true :=
  Eq.refl true
private theorem adjRaw307 :
    ((predecessorsFrom code307 vertices307 edges307).toList == adj307.toList) = true :=
  Eq.refl true

private theorem adjChecked307 :
    (letI := codeOrder code307; indexedPredecessors code307.graph) = adj307 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code307 vertices307 increasingRaw307,
    beq_iff_eq.mp edgesRaw307]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw307)

private theorem strict307 :
    4 * codeD code307 < (Fintype.card code307.Vertex - 6) * codeC code307 :=
  MostafaFinal.strict_of_compact code307 adj307 witness307 scaled307 2
    adjChecked307.symm bfsRaw307 scoresRaw307 marginRaw307

private theorem decoded307 : decodeKey 4 [19, 289, 289, 561, 820] = some code307 := by
  have hserial : serialCode code307 = [19, 289, 289, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code307 (by decide) (by decide +kernel)

private def code308 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 2, 3].get⟩
private def adj308 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 8, 9], [2, 4], [10, 11, 13], [2, 3], [2, 4], [4, 10], [6, 9], [6, 12], [11, 13], [6, 12]]
private def witness308 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (9, 2), (3, 1), (5, 1), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (8, 2), (2, 1), (4, 1), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (5, 2), (1, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (7, 2), (1, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 1), (3, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (0, 1), (6, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (6, 2), (0, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (4, 1), (2, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (1, 1), (7, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (7, 4), (9, 4), (5, 2), (6, 2), (2, 2), (8, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (1, 1), (7, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled308 : Vector Nat 14 := #v[0, 48, 146, 88, 170, 70, 122, 120, 70, 160, 144, 22, 2, 22]
private def vertices308 : Vector code308.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code308.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code308.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code308.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code308.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code308.extra 4))⟩]
private def edges308 : List (code308.Vertex × code308.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code308.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code308.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code308.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code308.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code308.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code308.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code308.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code308.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code308.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code308.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code308.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code308.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code308.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code308.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code308.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw308 : bfsCheck 14 (adjData adj308) (witnessData witness308) = true :=
  Eq.refl true
private theorem scoresRaw308 : scoresCheck 14 4 (witnessData witness308) scaled308.toList = true :=
  Eq.refl true
private theorem marginRaw308 : marginCheck 14 (adjData adj308) scaled308.toList = true :=
  Eq.refl true
private theorem increasingRaw308 : increasing (vertices308.toList.map (vertexKey code308)) = true :=
  Eq.refl true
private theorem edgesRaw308 : ((orderedEdges code308) == edges308) = true :=
  Eq.refl true
private theorem adjRaw308 :
    ((predecessorsFrom code308 vertices308 edges308).toList == adj308.toList) = true :=
  Eq.refl true

private theorem adjChecked308 :
    (letI := codeOrder code308; indexedPredecessors code308.graph) = adj308 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code308 vertices308 increasingRaw308,
    beq_iff_eq.mp edgesRaw308]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw308)

private theorem strict308 :
    4 * codeD code308 < (Fintype.card code308.Vertex - 6) * codeC code308 :=
  MostafaFinal.strict_of_compact code308 adj308 witness308 scaled308 4
    adjChecked308.symm bfsRaw308 scoresRaw308 marginRaw308

private theorem decoded308 : decodeKey 4 [19, 289, 289, 562, 819] = some code308 := by
  have hserial : serialCode code308 = [19, 289, 289, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code308 (by decide) (by decide +kernel)

private def code309 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 2, 0, 4].get⟩
private def adj309 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 10, 13], [2, 3], [2, 9], [4, 8], [6, 11], [10, 12], [11, 13], [6, 12]]
private def witness309 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (2, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (2, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled309 : Vector Nat 14 := #v[0, 12, 37, 22, 41, 30, 37, 30, 5, 6, 10, 1, 1, 10]
private def vertices309 : Vector code309.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code309.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code309.extra 4))⟩]
private def edges309 : List (code309.Vertex × code309.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code309.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code309.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code309.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code309.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code309.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code309.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code309.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code309.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code309.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code309.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code309.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw309 : bfsCheck 14 (adjData adj309) (witnessData witness309) = true :=
  Eq.refl true
private theorem scoresRaw309 : scoresCheck 14 1 (witnessData witness309) scaled309.toList = true :=
  Eq.refl true
private theorem marginRaw309 : marginCheck 14 (adjData adj309) scaled309.toList = true :=
  Eq.refl true
private theorem increasingRaw309 : increasing (vertices309.toList.map (vertexKey code309)) = true :=
  Eq.refl true
private theorem edgesRaw309 : ((orderedEdges code309) == edges309) = true :=
  Eq.refl true
private theorem adjRaw309 :
    ((predecessorsFrom code309 vertices309 edges309).toList == adj309.toList) = true :=
  Eq.refl true

private theorem adjChecked309 :
    (letI := codeOrder code309; indexedPredecessors code309.graph) = adj309 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code309 vertices309 increasingRaw309,
    beq_iff_eq.mp edgesRaw309]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw309)

private theorem strict309 :
    4 * codeD code309 < (Fintype.card code309.Vertex - 6) * codeC code309 :=
  MostafaFinal.strict_of_compact code309 adj309 witness309 scaled309 1
    adjChecked309.symm bfsRaw309 scoresRaw309 marginRaw309

private theorem decoded309 : decodeKey 4 [19, 289, 290, 560, 820] = some code309 := by
  have hserial : serialCode code309 = [19, 289, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code309 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [19, 288, 292, 560, 819],
  [19, 289, 289, 560, 821],
  [19, 289, 289, 561, 820],
  [19, 289, 289, 562, 819],
  [19, 289, 290, 560, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code305, code306, code307, code308, code309] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded305, decoded306, decoded307, decoded308, decoded309]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict305
  · exact strict306
  · exact strict307
  · exact strict308
  · exact strict309

end ScoreK4From0305To0310
