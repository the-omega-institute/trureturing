/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0515To0520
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

namespace ScoreK4From0515To0520

private def code515 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 2, 1, 4].get⟩
private def adj515 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 8, 10], [10, 11, 14], [3, 9], [2, 8], [4, 7], [2, 6], [4, 5], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness515 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 2), (4, 1), (7, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 2), (3, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 2), (2, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (0, 1), (5, 1), (4, 2), (3, 1), (4, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 2), (1, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (3, 1), (4, 2), (1, 1), (0, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 2), (0, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (1, 1), (6, 1), (5, 2), (4, 1), (5, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (5, 1), (8, 1), (4, 1), (2, 1), (7, 1), (6, 2), (5, 1), (6, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (5, 1), (8, 1), (4, 1), (2, 1), (7, 1), (6, 2), (5, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (1, 1), (6, 1), (5, 2), (4, 1), (5, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled515 : Vector Nat 15 := #v[0, 26, 97, 48, 102, 82, 66, 6, 7, 80, 90, 22, 2, 2, 22]
private def vertices515 : Vector code515.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code515.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code515.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code515.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code515.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code515.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code515.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code515.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code515.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code515.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code515.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code515.extra 4))⟩]
private def edges515 : List (code515.Vertex × code515.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code515.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code515.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code515.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code515.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code515.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code515.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code515.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code515.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code515.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code515.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code515.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code515.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code515.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code515.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code515.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code515.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code515.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code515.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code515.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code515.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code515.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code515.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw515 : bfsCheck 15 (adjData adj515) (witnessData witness515) = true :=
  Eq.refl true
private theorem scoresRaw515 : scoresCheck 15 2 (witnessData witness515) scaled515.toList = true :=
  Eq.refl true
private theorem marginRaw515 : marginCheck 15 (adjData adj515) scaled515.toList = true :=
  Eq.refl true
private theorem increasingRaw515 : increasing (vertices515.toList.map (vertexKey code515)) = true :=
  Eq.refl true
private theorem edgesRaw515 : ((orderedEdges code515) == edges515) = true :=
  Eq.refl true
private theorem adjRaw515 :
    ((predecessorsFrom code515 vertices515 edges515).toList == adj515.toList) = true :=
  Eq.refl true

private theorem adjChecked515 :
    (letI := codeOrder code515; indexedPredecessors code515.graph) = adj515 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code515 vertices515 increasingRaw515,
    beq_iff_eq.mp edgesRaw515]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw515)

private theorem strict515 :
    4 * codeD code515 < (Fintype.card code515.Vertex - 6) * codeC code515 :=
  MostafaFinal.strict_of_compact code515 adj515 witness515 scaled515 2
    adjChecked515.symm bfsRaw515 scoresRaw515 marginRaw515

private theorem decoded515 : decodeKey 4 [20, 288, 290, 561, 820] = some code515 := by
  have hserial : serialCode code515 = [20, 288, 290, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code515 (by decide) (by decide +kernel)

private def code516 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 2, 2, 3].get⟩
private def adj516 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 8, 10], [11, 12, 14], [3, 9], [2, 8], [4, 7], [2, 6], [4, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness516 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (9, 1), (3, 1), (6, 1), (7, 2), (4, 1), (7, 1), (8, 1), (10, 1), (11, 2), (10, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (8, 1), (2, 1), (5, 1), (6, 2), (3, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (7, 1), (1, 1), (4, 1), (5, 2), (2, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (0, 1), (6, 1), (5, 2), (4, 1), (5, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (6, 1), (0, 1), (3, 1), (4, 2), (1, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (4, 1), (4, 2), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (5, 1), (1, 1), (2, 1), (3, 2), (0, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 1), (9, 1), (5, 1), (8, 1), (4, 1), (1, 1), (7, 1), (6, 2), (5, 1), (6, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 2), (10, 2), (6, 2), (9, 2), (5, 2), (2, 2), (8, 2), (7, 4), (6, 2), (7, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (5, 1), (8, 1), (4, 1), (1, 1), (7, 1), (6, 2), (5, 1), (6, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled516 : Vector Nat 15 := #v[0, 52, 194, 96, 204, 134, 132, 12, 14, 160, 180, 160, 24, 2, 24]
private def vertices516 : Vector code516.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code516.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code516.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code516.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code516.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code516.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code516.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code516.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code516.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code516.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code516.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code516.extra 4))⟩]
private def edges516 : List (code516.Vertex × code516.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code516.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code516.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code516.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code516.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code516.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code516.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code516.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code516.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code516.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code516.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code516.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code516.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code516.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code516.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code516.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code516.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code516.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code516.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code516.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code516.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code516.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code516.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw516 : bfsCheck 15 (adjData adj516) (witnessData witness516) = true :=
  Eq.refl true
private theorem scoresRaw516 : scoresCheck 15 4 (witnessData witness516) scaled516.toList = true :=
  Eq.refl true
private theorem marginRaw516 : marginCheck 15 (adjData adj516) scaled516.toList = true :=
  Eq.refl true
private theorem increasingRaw516 : increasing (vertices516.toList.map (vertexKey code516)) = true :=
  Eq.refl true
private theorem edgesRaw516 : ((orderedEdges code516) == edges516) = true :=
  Eq.refl true
private theorem adjRaw516 :
    ((predecessorsFrom code516 vertices516 edges516).toList == adj516.toList) = true :=
  Eq.refl true

private theorem adjChecked516 :
    (letI := codeOrder code516; indexedPredecessors code516.graph) = adj516 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code516 vertices516 increasingRaw516,
    beq_iff_eq.mp edgesRaw516]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw516)

private theorem strict516 :
    4 * codeD code516 < (Fintype.card code516.Vertex - 6) * codeC code516 :=
  MostafaFinal.strict_of_compact code516 adj516 witness516 scaled516 4
    adjChecked516.symm bfsRaw516 scoresRaw516 marginRaw516

private theorem decoded516 : decodeKey 4 [20, 288, 290, 562, 819] = some code516 := by
  have hserial : serialCode code516 = [20, 288, 290, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code516 (by decide) (by decide +kernel)

private def code517 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 3, 0, 4].get⟩
private def adj517 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 9], [4, 11, 14], [3, 10], [2, 8], [7, 9], [4, 8], [2, 6], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness517 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (7, 1), (4, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 1), (5, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled517 : Vector Nat 15 := #v[0, 13, 51, 24, 51, 41, 33, 6, 1, 6, 40, 11, 1, 1, 11]
private def vertices517 : Vector code517.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code517.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code517.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code517.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code517.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code517.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code517.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code517.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code517.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code517.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code517.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code517.extra 4))⟩]
private def edges517 : List (code517.Vertex × code517.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code517.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code517.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code517.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code517.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code517.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code517.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code517.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code517.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code517.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code517.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code517.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code517.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code517.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code517.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code517.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code517.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code517.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code517.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code517.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code517.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code517.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code517.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw517 : bfsCheck 15 (adjData adj517) (witnessData witness517) = true :=
  Eq.refl true
private theorem scoresRaw517 : scoresCheck 15 1 (witnessData witness517) scaled517.toList = true :=
  Eq.refl true
private theorem marginRaw517 : marginCheck 15 (adjData adj517) scaled517.toList = true :=
  Eq.refl true
private theorem increasingRaw517 : increasing (vertices517.toList.map (vertexKey code517)) = true :=
  Eq.refl true
private theorem edgesRaw517 : ((orderedEdges code517) == edges517) = true :=
  Eq.refl true
private theorem adjRaw517 :
    ((predecessorsFrom code517 vertices517 edges517).toList == adj517.toList) = true :=
  Eq.refl true

private theorem adjChecked517 :
    (letI := codeOrder code517; indexedPredecessors code517.graph) = adj517 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code517 vertices517 increasingRaw517,
    beq_iff_eq.mp edgesRaw517]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw517)

private theorem strict517 :
    4 * codeD code517 < (Fintype.card code517.Vertex - 6) * codeC code517 :=
  MostafaFinal.strict_of_compact code517 adj517 witness517 scaled517 1
    adjChecked517.symm bfsRaw517 scoresRaw517 marginRaw517

private theorem decoded517 : decodeKey 4 [20, 288, 291, 560, 820] = some code517 := by
  have hserial : serialCode code517 = [20, 288, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code517 (by decide) (by decide +kernel)

private def code518 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 3, 1, 3].get⟩
private def adj518 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 9, 11], [11, 12, 14], [3, 10], [2, 8], [7, 9], [4, 8], [2, 6], [4, 5], [5, 13], [12, 14], [5, 13]]
private def witness518 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (7, 1), (4, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (0, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (1, 1), (6, 1), (5, 1), (5, 1), (4, 1), (5, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (4, 2), (2, 2), (7, 2), (6, 2), (6, 2), (5, 2), (6, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (1, 1), (6, 1), (5, 1), (5, 1), (4, 1), (5, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled518 : Vector Nat 15 := #v[0, 26, 102, 48, 102, 67, 66, 12, 2, 12, 80, 80, 12, 1, 12]
private def vertices518 : Vector code518.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code518.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code518.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code518.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code518.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code518.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code518.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code518.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code518.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code518.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code518.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code518.extra 4))⟩]
private def edges518 : List (code518.Vertex × code518.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code518.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code518.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code518.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code518.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code518.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code518.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code518.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code518.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code518.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code518.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code518.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code518.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code518.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code518.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code518.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code518.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code518.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code518.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code518.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code518.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code518.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code518.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw518 : bfsCheck 15 (adjData adj518) (witnessData witness518) = true :=
  Eq.refl true
private theorem scoresRaw518 : scoresCheck 15 2 (witnessData witness518) scaled518.toList = true :=
  Eq.refl true
private theorem marginRaw518 : marginCheck 15 (adjData adj518) scaled518.toList = true :=
  Eq.refl true
private theorem increasingRaw518 : increasing (vertices518.toList.map (vertexKey code518)) = true :=
  Eq.refl true
private theorem edgesRaw518 : ((orderedEdges code518) == edges518) = true :=
  Eq.refl true
private theorem adjRaw518 :
    ((predecessorsFrom code518 vertices518 edges518).toList == adj518.toList) = true :=
  Eq.refl true

private theorem adjChecked518 :
    (letI := codeOrder code518; indexedPredecessors code518.graph) = adj518 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code518 vertices518 increasingRaw518,
    beq_iff_eq.mp edgesRaw518]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw518)

private theorem strict518 :
    4 * codeD code518 < (Fintype.card code518.Vertex - 6) * codeC code518 :=
  MostafaFinal.strict_of_compact code518 adj518 witness518 scaled518 2
    adjChecked518.symm bfsRaw518 scoresRaw518 marginRaw518

private theorem decoded518 : decodeKey 4 [20, 288, 291, 561, 819] = some code518 := by
  have hserial : serialCode code518 = [20, 288, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code518 (by decide) (by decide +kernel)

private def code519 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 4, 0, 3].get⟩
private def adj519 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 11], [4, 12, 14], [3, 10], [2, 8], [7, 9], [8, 11], [2, 6], [4, 9], [5, 13], [12, 14], [5, 13]]
private def witness519 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (8, 2), (4, 1), (7, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (7, 2), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (4, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (4, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (5, 2), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 2), (2, 2), (6, 2), (5, 2), (6, 4), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (5, 2), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled519 : Vector Nat 15 := #v[0, 52, 212, 96, 198, 134, 132, 46, 18, 16, 160, 42, 24, 2, 24]
private def vertices519 : Vector code519.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code519.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code519.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code519.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code519.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code519.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code519.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code519.extra 0))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code519.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code519.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code519.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code519.extra 4))⟩]
private def edges519 : List (code519.Vertex × code519.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code519.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code519.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code519.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code519.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code519.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code519.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code519.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code519.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code519.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code519.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code519.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code519.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code519.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code519.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code519.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code519.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code519.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code519.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code519.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code519.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code519.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code519.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw519 : bfsCheck 15 (adjData adj519) (witnessData witness519) = true :=
  Eq.refl true
private theorem scoresRaw519 : scoresCheck 15 4 (witnessData witness519) scaled519.toList = true :=
  Eq.refl true
private theorem marginRaw519 : marginCheck 15 (adjData adj519) scaled519.toList = true :=
  Eq.refl true
private theorem increasingRaw519 : increasing (vertices519.toList.map (vertexKey code519)) = true :=
  Eq.refl true
private theorem edgesRaw519 : ((orderedEdges code519) == edges519) = true :=
  Eq.refl true
private theorem adjRaw519 :
    ((predecessorsFrom code519 vertices519 edges519).toList == adj519.toList) = true :=
  Eq.refl true

private theorem adjChecked519 :
    (letI := codeOrder code519; indexedPredecessors code519.graph) = adj519 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code519 vertices519 increasingRaw519,
    beq_iff_eq.mp edgesRaw519]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw519)

private theorem strict519 :
    4 * codeD code519 < (Fintype.card code519.Vertex - 6) * codeC code519 :=
  MostafaFinal.strict_of_compact code519 adj519 witness519 scaled519 4
    adjChecked519.symm bfsRaw519 scoresRaw519 marginRaw519

private theorem decoded519 : decodeKey 4 [20, 288, 292, 560, 819] = some code519 := by
  have hserial : serialCode code519 = [20, 288, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code519 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [20, 288, 290, 561, 820],
  [20, 288, 290, 562, 819],
  [20, 288, 291, 560, 820],
  [20, 288, 291, 561, 819],
  [20, 288, 292, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code515, code516, code517, code518, code519] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded515, decoded516, decoded517, decoded518, decoded519]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict515
  · exact strict516
  · exact strict517
  · exact strict518
  · exact strict519

end ScoreK4From0515To0520
