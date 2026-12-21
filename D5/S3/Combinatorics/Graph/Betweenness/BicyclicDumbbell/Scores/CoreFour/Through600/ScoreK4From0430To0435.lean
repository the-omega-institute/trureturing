/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0430To0435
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

namespace ScoreK4From0430To0435

private def code430 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 4, 3].get⟩
private def adj430 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [11, 12, 14], [2, 7], [3, 6], [3, 9], [8, 10], [9, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness430 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (9, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (10, 1), (11, 2), (10, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (8, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (7, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (0, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (7, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (6, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 1), (9, 1), (8, 1), (6, 1), (7, 1), (1, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 2), (10, 2), (9, 2), (7, 2), (8, 2), (2, 2), (9, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (8, 1), (6, 1), (7, 1), (1, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled430 : Vector Nat 15 := #v[0, 26, 50, 98, 54, 67, 6, 18, 98, 96, 90, 80, 12, 1, 12]
private def vertices430 : Vector code430.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code430.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code430.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code430.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code430.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code430.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code430.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code430.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code430.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code430.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code430.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code430.extra 4))⟩]
private def edges430 : List (code430.Vertex × code430.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code430.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code430.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code430.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code430.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code430.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code430.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code430.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code430.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code430.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code430.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code430.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code430.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code430.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code430.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code430.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code430.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code430.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code430.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code430.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code430.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code430.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code430.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw430 : bfsCheck 15 (adjData adj430) (witnessData witness430) = true :=
  Eq.refl true
private theorem scoresRaw430 : scoresCheck 15 2 (witnessData witness430) scaled430.toList = true :=
  Eq.refl true
private theorem marginRaw430 : marginCheck 15 (adjData adj430) scaled430.toList = true :=
  Eq.refl true
private theorem increasingRaw430 : increasing (vertices430.toList.map (vertexKey code430)) = true :=
  Eq.refl true
private theorem edgesRaw430 : ((orderedEdges code430) == edges430) = true :=
  Eq.refl true
private theorem adjRaw430 :
    ((predecessorsFrom code430 vertices430 edges430).toList == adj430.toList) = true :=
  Eq.refl true

private theorem adjChecked430 :
    (letI := codeOrder code430; indexedPredecessors code430.graph) = adj430 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code430 vertices430 increasingRaw430,
    beq_iff_eq.mp edgesRaw430]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw430)

private theorem strict430 :
    4 * codeD code430 < (Fintype.card code430.Vertex - 6) * codeC code430 :=
  MostafaFinal.strict_of_compact code430 adj430 witness430 scaled430 2
    adjChecked430.symm bfsRaw430 scoresRaw430 marginRaw430

private theorem decoded430 : decodeKey 4 [17, 289, 290, 564, 819] = some code430 := by
  have hserial : serialCode code430 = [17, 289, 290, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code430 (by decide) (by decide +kernel)

private def code431 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 0, 6].get⟩
private def adj431 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 9, 14], [2, 7], [6, 8], [3, 7], [5, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness431 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled431 : Vector Nat 15 := #v[0, 26, 59, 104, 59, 102, 10, 13, 25, 38, 22, 6, 6, 22, 38]
private def vertices431 : Vector code431.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code431.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code431.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code431.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code431.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code431.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code431.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code431.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code431.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code431.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code431.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code431.extra 4))⟩]
private def edges431 : List (code431.Vertex × code431.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code431.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code431.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code431.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code431.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code431.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code431.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code431.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code431.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code431.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code431.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code431.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code431.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code431.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code431.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code431.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code431.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code431.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code431.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code431.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code431.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code431.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code431.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw431 : bfsCheck 15 (adjData adj431) (witnessData witness431) = true :=
  Eq.refl true
private theorem scoresRaw431 : scoresCheck 15 2 (witnessData witness431) scaled431.toList = true :=
  Eq.refl true
private theorem marginRaw431 : marginCheck 15 (adjData adj431) scaled431.toList = true :=
  Eq.refl true
private theorem increasingRaw431 : increasing (vertices431.toList.map (vertexKey code431)) = true :=
  Eq.refl true
private theorem edgesRaw431 : ((orderedEdges code431) == edges431) = true :=
  Eq.refl true
private theorem adjRaw431 :
    ((predecessorsFrom code431 vertices431 edges431).toList == adj431.toList) = true :=
  Eq.refl true

private theorem adjChecked431 :
    (letI := codeOrder code431; indexedPredecessors code431.graph) = adj431 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code431 vertices431 increasingRaw431,
    beq_iff_eq.mp edgesRaw431]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw431)

private theorem strict431 :
    4 * codeD code431 < (Fintype.card code431.Vertex - 6) * codeC code431 :=
  MostafaFinal.strict_of_compact code431 adj431 witness431 scaled431 2
    adjChecked431.symm bfsRaw431 scoresRaw431 marginRaw431

private theorem decoded431 : decodeKey 4 [17, 289, 291, 560, 822] = some code431 := by
  have hserial : serialCode code431 = [17, 289, 291, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code431 (by decide) (by decide +kernel)

private def code432 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 1, 5].get⟩
private def adj432 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [9, 10, 14], [2, 7], [6, 8], [3, 7], [3, 5], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness432 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (8, 4), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled432 : Vector Nat 15 := #v[0, 52, 118, 208, 118, 188, 20, 26, 50, 192, 62, 26, 8, 26, 62]
private def vertices432 : Vector code432.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code432.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code432.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code432.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code432.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code432.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code432.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code432.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code432.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code432.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code432.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code432.extra 4))⟩]
private def edges432 : List (code432.Vertex × code432.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code432.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code432.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code432.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code432.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code432.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code432.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code432.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code432.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code432.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code432.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code432.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code432.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code432.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code432.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code432.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code432.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code432.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code432.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code432.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code432.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code432.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code432.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw432 : bfsCheck 15 (adjData adj432) (witnessData witness432) = true :=
  Eq.refl true
private theorem scoresRaw432 : scoresCheck 15 4 (witnessData witness432) scaled432.toList = true :=
  Eq.refl true
private theorem marginRaw432 : marginCheck 15 (adjData adj432) scaled432.toList = true :=
  Eq.refl true
private theorem increasingRaw432 : increasing (vertices432.toList.map (vertexKey code432)) = true :=
  Eq.refl true
private theorem edgesRaw432 : ((orderedEdges code432) == edges432) = true :=
  Eq.refl true
private theorem adjRaw432 :
    ((predecessorsFrom code432 vertices432 edges432).toList == adj432.toList) = true :=
  Eq.refl true

private theorem adjChecked432 :
    (letI := codeOrder code432; indexedPredecessors code432.graph) = adj432 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code432 vertices432 increasingRaw432,
    beq_iff_eq.mp edgesRaw432]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw432)

private theorem strict432 :
    4 * codeD code432 < (Fintype.card code432.Vertex - 6) * codeC code432 :=
  MostafaFinal.strict_of_compact code432 adj432 witness432 scaled432 4
    adjChecked432.symm bfsRaw432 scoresRaw432 marginRaw432

private theorem decoded432 : decodeKey 4 [17, 289, 291, 561, 821] = some code432 := by
  have hserial : serialCode code432 = [17, 289, 291, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code432 (by decide) (by decide +kernel)

private def code433 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 2, 4].get⟩
private def adj433 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [10, 11, 14], [2, 7], [6, 8], [3, 7], [3, 10], [5, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness433 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (6, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled433 : Vector Nat 15 := #v[0, 26, 59, 104, 59, 82, 10, 13, 25, 96, 90, 22, 2, 2, 22]
private def vertices433 : Vector code433.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code433.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code433.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code433.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code433.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code433.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code433.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code433.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code433.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code433.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code433.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code433.extra 4))⟩]
private def edges433 : List (code433.Vertex × code433.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code433.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code433.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code433.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code433.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code433.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code433.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code433.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code433.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code433.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code433.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code433.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code433.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code433.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code433.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code433.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code433.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code433.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code433.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code433.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code433.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code433.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code433.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw433 : bfsCheck 15 (adjData adj433) (witnessData witness433) = true :=
  Eq.refl true
private theorem scoresRaw433 : scoresCheck 15 2 (witnessData witness433) scaled433.toList = true :=
  Eq.refl true
private theorem marginRaw433 : marginCheck 15 (adjData adj433) scaled433.toList = true :=
  Eq.refl true
private theorem increasingRaw433 : increasing (vertices433.toList.map (vertexKey code433)) = true :=
  Eq.refl true
private theorem edgesRaw433 : ((orderedEdges code433) == edges433) = true :=
  Eq.refl true
private theorem adjRaw433 :
    ((predecessorsFrom code433 vertices433 edges433).toList == adj433.toList) = true :=
  Eq.refl true

private theorem adjChecked433 :
    (letI := codeOrder code433; indexedPredecessors code433.graph) = adj433 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code433 vertices433 increasingRaw433,
    beq_iff_eq.mp edgesRaw433]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw433)

private theorem strict433 :
    4 * codeD code433 < (Fintype.card code433.Vertex - 6) * codeC code433 :=
  MostafaFinal.strict_of_compact code433 adj433 witness433 scaled433 2
    adjChecked433.symm bfsRaw433 scoresRaw433 marginRaw433

private theorem decoded433 : decodeKey 4 [17, 289, 291, 562, 820] = some code433 := by
  have hserial : serialCode code433 = [17, 289, 291, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code433 (by decide) (by decide +kernel)

private def code434 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 3, 3].get⟩
private def adj434 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [11, 12, 14], [2, 7], [6, 8], [3, 7], [3, 10], [9, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness434 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (8, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (7, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (8, 2), (6, 2), (7, 2), (2, 2), (9, 4), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled434 : Vector Nat 15 := #v[0, 52, 118, 208, 118, 134, 20, 26, 50, 192, 180, 160, 24, 2, 24]
private def vertices434 : Vector code434.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code434.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code434.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code434.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code434.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code434.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code434.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code434.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code434.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code434.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code434.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code434.extra 4))⟩]
private def edges434 : List (code434.Vertex × code434.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code434.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code434.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code434.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code434.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code434.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code434.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code434.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code434.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code434.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code434.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code434.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code434.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code434.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code434.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code434.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code434.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code434.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code434.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code434.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code434.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code434.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code434.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw434 : bfsCheck 15 (adjData adj434) (witnessData witness434) = true :=
  Eq.refl true
private theorem scoresRaw434 : scoresCheck 15 4 (witnessData witness434) scaled434.toList = true :=
  Eq.refl true
private theorem marginRaw434 : marginCheck 15 (adjData adj434) scaled434.toList = true :=
  Eq.refl true
private theorem increasingRaw434 : increasing (vertices434.toList.map (vertexKey code434)) = true :=
  Eq.refl true
private theorem edgesRaw434 : ((orderedEdges code434) == edges434) = true :=
  Eq.refl true
private theorem adjRaw434 :
    ((predecessorsFrom code434 vertices434 edges434).toList == adj434.toList) = true :=
  Eq.refl true

private theorem adjChecked434 :
    (letI := codeOrder code434; indexedPredecessors code434.graph) = adj434 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code434 vertices434 increasingRaw434,
    beq_iff_eq.mp edgesRaw434]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw434)

private theorem strict434 :
    4 * codeD code434 < (Fintype.card code434.Vertex - 6) * codeC code434 :=
  MostafaFinal.strict_of_compact code434 adj434 witness434 scaled434 4
    adjChecked434.symm bfsRaw434 scoresRaw434 marginRaw434

private theorem decoded434 : decodeKey 4 [17, 289, 291, 563, 819] = some code434 := by
  have hserial : serialCode code434 = [17, 289, 291, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code434 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 290, 564, 819],
  [17, 289, 291, 560, 822],
  [17, 289, 291, 561, 821],
  [17, 289, 291, 562, 820],
  [17, 289, 291, 563, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code430, code431, code432, code433, code434] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded430, decoded431, decoded432, decoded433, decoded434]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict430
  · exact strict431
  · exact strict432
  · exact strict433
  · exact strict434

end ScoreK4From0430To0435
