/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0330To0335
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

namespace ScoreK4From0330To0335

private def code330 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 2, 6].get⟩
private def adj330 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 7], [8, 9, 14], [1, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness330 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled330 : Vector Nat 15 := #v[0, 23, 47, 51, 2, 1, 10, 48, 49, 19, 11, 3, 3, 11, 19]
private def vertices330 : Vector code330.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code330.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code330.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code330.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code330.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code330.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code330.extra 4))⟩]
private def edges330 : List (code330.Vertex × code330.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code330.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code330.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code330.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code330.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code330.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code330.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code330.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code330.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code330.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code330.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code330.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code330.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code330.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code330.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code330.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code330.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code330.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw330 : bfsCheck 15 (adjData adj330) (witnessData witness330) = true :=
  Eq.refl true
private theorem scoresRaw330 : scoresCheck 15 1 (witnessData witness330) scaled330.toList = true :=
  Eq.refl true
private theorem marginRaw330 : marginCheck 15 (adjData adj330) scaled330.toList = true :=
  Eq.refl true
private theorem increasingRaw330 : increasing (vertices330.toList.map (vertexKey code330)) = true :=
  Eq.refl true
private theorem edgesRaw330 : ((orderedEdges code330) == edges330) = true :=
  Eq.refl true
private theorem adjRaw330 :
    ((predecessorsFrom code330 vertices330 edges330).toList == adj330.toList) = true :=
  Eq.refl true

private theorem adjChecked330 :
    (letI := codeOrder code330; indexedPredecessors code330.graph) = adj330 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code330 vertices330 increasingRaw330,
    beq_iff_eq.mp edgesRaw330]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw330)

private theorem strict330 :
    4 * codeD code330 < (Fintype.card code330.Vertex - 6) * codeC code330 :=
  MostafaFinal.strict_of_compact code330 adj330 witness330 scaled330 1
    adjChecked330.symm bfsRaw330 scoresRaw330 marginRaw330

private theorem decoded330 : decodeKey 4 [16, 288, 291, 562, 822] = some code330 := by
  have hserial : serialCode code330 = [16, 288, 291, 562, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code330 (by decide) (by decide +kernel)

private def code331 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 3, 5].get⟩
private def adj331 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 7], [9, 10, 14], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [3, 8], [3, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness331 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (7, 2), (3, 2), (9, 2), (9, 2), (8, 2), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled331 : Vector Nat 15 := #v[0, 46, 94, 94, 4, 2, 20, 96, 98, 96, 31, 13, 4, 13, 31]
private def vertices331 : Vector code331.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code331.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code331.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code331.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code331.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code331.extra 4))⟩]
private def edges331 : List (code331.Vertex × code331.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code331.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code331.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code331.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code331.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code331.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code331.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code331.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code331.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code331.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code331.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code331.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code331.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code331.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code331.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code331.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code331.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw331 : bfsCheck 15 (adjData adj331) (witnessData witness331) = true :=
  Eq.refl true
private theorem scoresRaw331 : scoresCheck 15 2 (witnessData witness331) scaled331.toList = true :=
  Eq.refl true
private theorem marginRaw331 : marginCheck 15 (adjData adj331) scaled331.toList = true :=
  Eq.refl true
private theorem increasingRaw331 : increasing (vertices331.toList.map (vertexKey code331)) = true :=
  Eq.refl true
private theorem edgesRaw331 : ((orderedEdges code331) == edges331) = true :=
  Eq.refl true
private theorem adjRaw331 :
    ((predecessorsFrom code331 vertices331 edges331).toList == adj331.toList) = true :=
  Eq.refl true

private theorem adjChecked331 :
    (letI := codeOrder code331; indexedPredecessors code331.graph) = adj331 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code331 vertices331 increasingRaw331,
    beq_iff_eq.mp edgesRaw331]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw331)

private theorem strict331 :
    4 * codeD code331 < (Fintype.card code331.Vertex - 6) * codeC code331 :=
  MostafaFinal.strict_of_compact code331 adj331 witness331 scaled331 2
    adjChecked331.symm bfsRaw331 scoresRaw331 marginRaw331

private theorem decoded331 : decodeKey 4 [16, 288, 291, 563, 821] = some code331 := by
  have hserial : serialCode code331 = [16, 288, 291, 563, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code331 (by decide) (by decide +kernel)

private def code332 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 4, 4].get⟩
private def adj332 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 7], [10, 11, 14], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [3, 9], [3, 12], [11, 13], [12, 14], [3, 13]]
private def witness332 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (7, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(3, 1), (2, 1), (2, 1), (7, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (2, 1), (9, 1), (9, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (2, 1), (9, 1), (9, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled332 : Vector Nat 15 := #v[0, 23, 47, 41, 2, 1, 10, 48, 49, 48, 45, 11, 1, 1, 11]
private def vertices332 : Vector code332.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code332.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code332.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code332.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code332.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code332.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code332.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code332.extra 4))⟩]
private def edges332 : List (code332.Vertex × code332.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code332.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code332.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code332.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code332.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code332.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code332.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code332.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code332.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code332.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code332.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code332.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code332.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code332.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code332.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code332.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code332.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code332.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code332.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw332 : bfsCheck 15 (adjData adj332) (witnessData witness332) = true :=
  Eq.refl true
private theorem scoresRaw332 : scoresCheck 15 1 (witnessData witness332) scaled332.toList = true :=
  Eq.refl true
private theorem marginRaw332 : marginCheck 15 (adjData adj332) scaled332.toList = true :=
  Eq.refl true
private theorem increasingRaw332 : increasing (vertices332.toList.map (vertexKey code332)) = true :=
  Eq.refl true
private theorem edgesRaw332 : ((orderedEdges code332) == edges332) = true :=
  Eq.refl true
private theorem adjRaw332 :
    ((predecessorsFrom code332 vertices332 edges332).toList == adj332.toList) = true :=
  Eq.refl true

private theorem adjChecked332 :
    (letI := codeOrder code332; indexedPredecessors code332.graph) = adj332 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code332 vertices332 increasingRaw332,
    beq_iff_eq.mp edgesRaw332]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw332)

private theorem strict332 :
    4 * codeD code332 < (Fintype.card code332.Vertex - 6) * codeC code332 :=
  MostafaFinal.strict_of_compact code332 adj332 witness332 scaled332 1
    adjChecked332.symm bfsRaw332 scoresRaw332 marginRaw332

private theorem decoded332 : decodeKey 4 [16, 288, 291, 564, 820] = some code332 := by
  have hserial : serialCode code332 = [16, 288, 291, 564, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code332 (by decide) (by decide +kernel)

private def code333 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 5, 3].get⟩
private def adj333 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 7], [11, 12, 14], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10], [3, 13], [12, 14], [3, 13]]
private def witness333 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (8, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (7, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (6, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 1), (7, 1), (6, 1), (0, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (8, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(3, 1), (2, 1), (2, 1), (8, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(3, 1), (2, 1), (1, 1), (7, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (1, 1), (9, 1), (9, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (8, 2), (2, 2), (10, 2), (10, 2), (9, 2), (7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (1, 1), (9, 1), (9, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled333 : Vector Nat 15 := #v[0, 46, 94, 67, 4, 2, 20, 96, 98, 96, 90, 80, 12, 1, 12]
private def vertices333 : Vector code333.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code333.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code333.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code333.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code333.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code333.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code333.extra 4))⟩]
private def edges333 : List (code333.Vertex × code333.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code333.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code333.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code333.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code333.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code333.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code333.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code333.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code333.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code333.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code333.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code333.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code333.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code333.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code333.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code333.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code333.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code333.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw333 : bfsCheck 15 (adjData adj333) (witnessData witness333) = true :=
  Eq.refl true
private theorem scoresRaw333 : scoresCheck 15 2 (witnessData witness333) scaled333.toList = true :=
  Eq.refl true
private theorem marginRaw333 : marginCheck 15 (adjData adj333) scaled333.toList = true :=
  Eq.refl true
private theorem increasingRaw333 : increasing (vertices333.toList.map (vertexKey code333)) = true :=
  Eq.refl true
private theorem edgesRaw333 : ((orderedEdges code333) == edges333) = true :=
  Eq.refl true
private theorem adjRaw333 :
    ((predecessorsFrom code333 vertices333 edges333).toList == adj333.toList) = true :=
  Eq.refl true

private theorem adjChecked333 :
    (letI := codeOrder code333; indexedPredecessors code333.graph) = adj333 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code333 vertices333 increasingRaw333,
    beq_iff_eq.mp edgesRaw333]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw333)

private theorem strict333 :
    4 * codeD code333 < (Fintype.card code333.Vertex - 6) * codeC code333 :=
  MostafaFinal.strict_of_compact code333 adj333 witness333 scaled333 2
    adjChecked333.symm bfsRaw333 scoresRaw333 marginRaw333

private theorem decoded333 : decodeKey 4 [16, 288, 291, 565, 819] = some code333 := by
  have hserial : serialCode code333 = [16, 288, 291, 565, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code333 (by decide) (by decide +kernel)

private def code334 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 0, 7].get⟩
private def adj334 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 8, 14], [1, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness334 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (7, 2), (8, 4), (7, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled334 : Vector Nat 15 := #v[0, 108, 206, 214, 30, 10, 24, 58, 88, 60, 32, 18, 32, 60, 88]
private def vertices334 : Vector code334.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code334.extra 4))⟩]
private def edges334 : List (code334.Vertex × code334.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code334.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code334.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code334.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code334.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code334.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code334.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code334.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code334.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code334.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code334.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code334.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code334.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw334 : bfsCheck 15 (adjData adj334) (witnessData witness334) = true :=
  Eq.refl true
private theorem scoresRaw334 : scoresCheck 15 4 (witnessData witness334) scaled334.toList = true :=
  Eq.refl true
private theorem marginRaw334 : marginCheck 15 (adjData adj334) scaled334.toList = true :=
  Eq.refl true
private theorem increasingRaw334 : increasing (vertices334.toList.map (vertexKey code334)) = true :=
  Eq.refl true
private theorem edgesRaw334 : ((orderedEdges code334) == edges334) = true :=
  Eq.refl true
private theorem adjRaw334 :
    ((predecessorsFrom code334 vertices334 edges334).toList == adj334.toList) = true :=
  Eq.refl true

private theorem adjChecked334 :
    (letI := codeOrder code334; indexedPredecessors code334.graph) = adj334 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code334 vertices334 increasingRaw334,
    beq_iff_eq.mp edgesRaw334]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw334)

private theorem strict334 :
    4 * codeD code334 < (Fintype.card code334.Vertex - 6) * codeC code334 :=
  MostafaFinal.strict_of_compact code334 adj334 witness334 scaled334 4
    adjChecked334.symm bfsRaw334 scoresRaw334 marginRaw334

private theorem decoded334 : decodeKey 4 [16, 288, 292, 560, 823] = some code334 := by
  have hserial : serialCode code334 = [16, 288, 292, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code334 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 291, 562, 822],
  [16, 288, 291, 563, 821],
  [16, 288, 291, 564, 820],
  [16, 288, 291, 565, 819],
  [16, 288, 292, 560, 823]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code330, code331, code332, code333, code334] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded330, decoded331, decoded332, decoded333, decoded334]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict330
  · exact strict331
  · exact strict332
  · exact strict333
  · exact strict334

end ScoreK4From0330To0335
