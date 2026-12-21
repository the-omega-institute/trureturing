/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0460To0465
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

namespace ScoreK4From0460To0465

private def code460 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 1, 5].get⟩
private def adj460 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [9, 10, 14], [2, 7], [6, 8], [4, 7], [4, 5], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness460 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (3, 2), (7, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled460 : Vector Nat 15 := #v[0, 26, 82, 48, 106, 94, 8, 2, 16, 96, 31, 13, 4, 13, 31]
private def vertices460 : Vector code460.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code460.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code460.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code460.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code460.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code460.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code460.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code460.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code460.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code460.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code460.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code460.extra 4))⟩]
private def edges460 : List (code460.Vertex × code460.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code460.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code460.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code460.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code460.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code460.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code460.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code460.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code460.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code460.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code460.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code460.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code460.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code460.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code460.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code460.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code460.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code460.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code460.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code460.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code460.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code460.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code460.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw460 : bfsCheck 15 (adjData adj460) (witnessData witness460) = true :=
  Eq.refl true
private theorem scoresRaw460 : scoresCheck 15 2 (witnessData witness460) scaled460.toList = true :=
  Eq.refl true
private theorem marginRaw460 : marginCheck 15 (adjData adj460) scaled460.toList = true :=
  Eq.refl true
private theorem increasingRaw460 : increasing (vertices460.toList.map (vertexKey code460)) = true :=
  Eq.refl true
private theorem edgesRaw460 : ((orderedEdges code460) == edges460) = true :=
  Eq.refl true
private theorem adjRaw460 :
    ((predecessorsFrom code460 vertices460 edges460).toList == adj460.toList) = true :=
  Eq.refl true

private theorem adjChecked460 :
    (letI := codeOrder code460; indexedPredecessors code460.graph) = adj460 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code460 vertices460 increasingRaw460,
    beq_iff_eq.mp edgesRaw460]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw460)

private theorem strict460 :
    4 * codeD code460 < (Fintype.card code460.Vertex - 6) * codeC code460 :=
  MostafaFinal.strict_of_compact code460 adj460 witness460 scaled460 2
    adjChecked460.symm bfsRaw460 scoresRaw460 marginRaw460

private theorem decoded460 : decodeKey 4 [18, 288, 291, 561, 821] = some code460 := by
  have hserial : serialCode code460 = [18, 288, 291, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code460 (by decide) (by decide +kernel)

private def code461 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 2, 4].get⟩
private def adj461 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [10, 11, 14], [2, 7], [6, 8], [4, 7], [4, 10], [5, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness461 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled461 : Vector Nat 15 := #v[0, 13, 41, 24, 53, 41, 4, 1, 8, 48, 45, 11, 1, 1, 11]
private def vertices461 : Vector code461.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code461.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code461.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code461.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code461.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code461.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code461.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code461.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code461.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code461.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code461.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code461.extra 4))⟩]
private def edges461 : List (code461.Vertex × code461.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code461.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code461.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code461.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code461.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code461.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code461.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code461.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code461.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code461.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code461.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code461.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code461.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code461.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code461.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code461.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code461.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code461.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code461.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code461.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code461.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code461.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code461.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw461 : bfsCheck 15 (adjData adj461) (witnessData witness461) = true :=
  Eq.refl true
private theorem scoresRaw461 : scoresCheck 15 1 (witnessData witness461) scaled461.toList = true :=
  Eq.refl true
private theorem marginRaw461 : marginCheck 15 (adjData adj461) scaled461.toList = true :=
  Eq.refl true
private theorem increasingRaw461 : increasing (vertices461.toList.map (vertexKey code461)) = true :=
  Eq.refl true
private theorem edgesRaw461 : ((orderedEdges code461) == edges461) = true :=
  Eq.refl true
private theorem adjRaw461 :
    ((predecessorsFrom code461 vertices461 edges461).toList == adj461.toList) = true :=
  Eq.refl true

private theorem adjChecked461 :
    (letI := codeOrder code461; indexedPredecessors code461.graph) = adj461 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code461 vertices461 increasingRaw461,
    beq_iff_eq.mp edgesRaw461]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw461)

private theorem strict461 :
    4 * codeD code461 < (Fintype.card code461.Vertex - 6) * codeC code461 :=
  MostafaFinal.strict_of_compact code461 adj461 witness461 scaled461 1
    adjChecked461.symm bfsRaw461 scoresRaw461 marginRaw461

private theorem decoded461 : decodeKey 4 [18, 288, 291, 562, 820] = some code461 := by
  have hserial : serialCode code461 = [18, 288, 291, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code461 (by decide) (by decide +kernel)

private def code462 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 3, 3].get⟩
private def adj462 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [11, 12, 14], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness462 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (8, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (7, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (5, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (6, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (6, 2), (2, 2), (8, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled462 : Vector Nat 15 := #v[0, 26, 82, 48, 106, 67, 8, 2, 16, 96, 90, 80, 12, 1, 12]
private def vertices462 : Vector code462.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code462.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code462.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code462.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code462.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code462.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code462.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code462.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code462.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code462.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code462.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code462.extra 4))⟩]
private def edges462 : List (code462.Vertex × code462.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code462.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code462.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code462.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code462.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code462.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code462.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code462.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code462.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code462.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code462.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code462.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code462.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code462.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code462.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code462.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code462.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code462.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code462.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code462.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code462.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code462.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code462.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw462 : bfsCheck 15 (adjData adj462) (witnessData witness462) = true :=
  Eq.refl true
private theorem scoresRaw462 : scoresCheck 15 2 (witnessData witness462) scaled462.toList = true :=
  Eq.refl true
private theorem marginRaw462 : marginCheck 15 (adjData adj462) scaled462.toList = true :=
  Eq.refl true
private theorem increasingRaw462 : increasing (vertices462.toList.map (vertexKey code462)) = true :=
  Eq.refl true
private theorem edgesRaw462 : ((orderedEdges code462) == edges462) = true :=
  Eq.refl true
private theorem adjRaw462 :
    ((predecessorsFrom code462 vertices462 edges462).toList == adj462.toList) = true :=
  Eq.refl true

private theorem adjChecked462 :
    (letI := codeOrder code462; indexedPredecessors code462.graph) = adj462 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code462 vertices462 increasingRaw462,
    beq_iff_eq.mp edgesRaw462]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw462)

private theorem strict462 :
    4 * codeD code462 < (Fintype.card code462.Vertex - 6) * codeC code462 :=
  MostafaFinal.strict_of_compact code462 adj462 witness462 scaled462 2
    adjChecked462.symm bfsRaw462 scoresRaw462 marginRaw462

private theorem decoded462 : decodeKey 4 [18, 288, 291, 563, 819] = some code462 := by
  have hserial : serialCode code462 = [18, 288, 291, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code462 (by decide) (by decide +kernel)

private def code463 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 4, 0, 5].get⟩
private def adj463 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 10, 14], [2, 7], [6, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness463 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (3, 2), (6, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled463 : Vector Nat 15 := #v[0, 52, 176, 96, 218, 188, 38, 14, 20, 50, 62, 26, 8, 26, 62]
private def vertices463 : Vector code463.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code463.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code463.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code463.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code463.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code463.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code463.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code463.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code463.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code463.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code463.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code463.extra 4))⟩]
private def edges463 : List (code463.Vertex × code463.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code463.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code463.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code463.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code463.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code463.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code463.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code463.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code463.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code463.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code463.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code463.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code463.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code463.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code463.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code463.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code463.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code463.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code463.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code463.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code463.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code463.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code463.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw463 : bfsCheck 15 (adjData adj463) (witnessData witness463) = true :=
  Eq.refl true
private theorem scoresRaw463 : scoresCheck 15 4 (witnessData witness463) scaled463.toList = true :=
  Eq.refl true
private theorem marginRaw463 : marginCheck 15 (adjData adj463) scaled463.toList = true :=
  Eq.refl true
private theorem increasingRaw463 : increasing (vertices463.toList.map (vertexKey code463)) = true :=
  Eq.refl true
private theorem edgesRaw463 : ((orderedEdges code463) == edges463) = true :=
  Eq.refl true
private theorem adjRaw463 :
    ((predecessorsFrom code463 vertices463 edges463).toList == adj463.toList) = true :=
  Eq.refl true

private theorem adjChecked463 :
    (letI := codeOrder code463; indexedPredecessors code463.graph) = adj463 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code463 vertices463 increasingRaw463,
    beq_iff_eq.mp edgesRaw463]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw463)

private theorem strict463 :
    4 * codeD code463 < (Fintype.card code463.Vertex - 6) * codeC code463 :=
  MostafaFinal.strict_of_compact code463 adj463 witness463 scaled463 4
    adjChecked463.symm bfsRaw463 scoresRaw463 marginRaw463

private theorem decoded463 : decodeKey 4 [18, 288, 292, 560, 821] = some code463 := by
  have hserial : serialCode code463 = [18, 288, 292, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code463 (by decide) (by decide +kernel)

private def code464 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 4, 1, 4].get⟩
private def adj464 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 10], [10, 11, 14], [2, 7], [6, 8], [7, 9], [4, 8], [4, 5], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness464 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled464 : Vector Nat 15 := #v[0, 26, 88, 48, 109, 82, 19, 7, 10, 25, 90, 22, 2, 2, 22]
private def vertices464 : Vector code464.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code464.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code464.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code464.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code464.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code464.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code464.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code464.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code464.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code464.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code464.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code464.extra 4))⟩]
private def edges464 : List (code464.Vertex × code464.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code464.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code464.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code464.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code464.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code464.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code464.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code464.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code464.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code464.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code464.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code464.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code464.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code464.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code464.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code464.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code464.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code464.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code464.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code464.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code464.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code464.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code464.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw464 : bfsCheck 15 (adjData adj464) (witnessData witness464) = true :=
  Eq.refl true
private theorem scoresRaw464 : scoresCheck 15 2 (witnessData witness464) scaled464.toList = true :=
  Eq.refl true
private theorem marginRaw464 : marginCheck 15 (adjData adj464) scaled464.toList = true :=
  Eq.refl true
private theorem increasingRaw464 : increasing (vertices464.toList.map (vertexKey code464)) = true :=
  Eq.refl true
private theorem edgesRaw464 : ((orderedEdges code464) == edges464) = true :=
  Eq.refl true
private theorem adjRaw464 :
    ((predecessorsFrom code464 vertices464 edges464).toList == adj464.toList) = true :=
  Eq.refl true

private theorem adjChecked464 :
    (letI := codeOrder code464; indexedPredecessors code464.graph) = adj464 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code464 vertices464 increasingRaw464,
    beq_iff_eq.mp edgesRaw464]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw464)

private theorem strict464 :
    4 * codeD code464 < (Fintype.card code464.Vertex - 6) * codeC code464 :=
  MostafaFinal.strict_of_compact code464 adj464 witness464 scaled464 2
    adjChecked464.symm bfsRaw464 scoresRaw464 marginRaw464

private theorem decoded464 : decodeKey 4 [18, 288, 292, 561, 820] = some code464 := by
  have hserial : serialCode code464 = [18, 288, 292, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code464 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 288, 291, 561, 821],
  [18, 288, 291, 562, 820],
  [18, 288, 291, 563, 819],
  [18, 288, 292, 560, 821],
  [18, 288, 292, 561, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code460, code461, code462, code463, code464] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded460, decoded461, decoded462, decoded463, decoded464]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict460
  · exact strict461
  · exact strict462
  · exact strict463
  · exact strict464

end ScoreK4From0460To0465
