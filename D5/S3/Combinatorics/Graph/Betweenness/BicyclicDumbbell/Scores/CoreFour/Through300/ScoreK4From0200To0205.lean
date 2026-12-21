/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0200To0205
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

namespace ScoreK4From0200To0205

private def code200 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 0, 5].get⟩
private def adj200 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 9, 13], [1, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness200 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled200 : Vector Nat 14 := #v[0, 54, 94, 84, 22, 8, 6, 18, 32, 28, 12, 4, 12, 28]
private def vertices200 : Vector code200.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code200.extra 4))⟩]
private def edges200 : List (code200.Vertex × code200.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code200.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code200.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code200.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code200.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code200.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw200 : bfsCheck 14 (adjData adj200) (witnessData witness200) = true :=
  Eq.refl true
private theorem scoresRaw200 : scoresCheck 14 2 (witnessData witness200) scaled200.toList = true :=
  Eq.refl true
private theorem marginRaw200 : marginCheck 14 (adjData adj200) scaled200.toList = true :=
  Eq.refl true
private theorem increasingRaw200 : increasing (vertices200.toList.map (vertexKey code200)) = true :=
  Eq.refl true
private theorem edgesRaw200 : ((orderedEdges code200) == edges200) = true :=
  Eq.refl true
private theorem adjRaw200 :
    ((predecessorsFrom code200 vertices200 edges200).toList == adj200.toList) = true :=
  Eq.refl true

private theorem adjChecked200 :
    (letI := codeOrder code200; indexedPredecessors code200.graph) = adj200 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code200 vertices200 increasingRaw200,
    beq_iff_eq.mp edgesRaw200]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw200)

private theorem strict200 :
    4 * codeD code200 < (Fintype.card code200.Vertex - 6) * codeC code200 :=
  MostafaFinal.strict_of_compact code200 adj200 witness200 scaled200 2
    adjChecked200.symm bfsRaw200 scoresRaw200 marginRaw200

private theorem decoded200 : decodeKey 4 [16, 288, 293, 560, 821] = some code200 := by
  have hserial : serialCode code200 = [16, 288, 293, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code200 (by decide) (by decide +kernel)

private def code201 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 1, 4].get⟩
private def adj201 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 9], [8, 10, 13], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [2, 7], [3, 11], [10, 12], [11, 13], [3, 12]]
private def witness201 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled201 : Vector Nat 14 := #v[0, 27, 47, 37, 11, 4, 3, 9, 40, 16, 10, 1, 1, 10]
private def vertices201 : Vector code201.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code201.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code201.extra 4))⟩]
private def edges201 : List (code201.Vertex × code201.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code201.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code201.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code201.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code201.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code201.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code201.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw201 : bfsCheck 14 (adjData adj201) (witnessData witness201) = true :=
  Eq.refl true
private theorem scoresRaw201 : scoresCheck 14 1 (witnessData witness201) scaled201.toList = true :=
  Eq.refl true
private theorem marginRaw201 : marginCheck 14 (adjData adj201) scaled201.toList = true :=
  Eq.refl true
private theorem increasingRaw201 : increasing (vertices201.toList.map (vertexKey code201)) = true :=
  Eq.refl true
private theorem edgesRaw201 : ((orderedEdges code201) == edges201) = true :=
  Eq.refl true
private theorem adjRaw201 :
    ((predecessorsFrom code201 vertices201 edges201).toList == adj201.toList) = true :=
  Eq.refl true

private theorem adjChecked201 :
    (letI := codeOrder code201; indexedPredecessors code201.graph) = adj201 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code201 vertices201 increasingRaw201,
    beq_iff_eq.mp edgesRaw201]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw201)

private theorem strict201 :
    4 * codeD code201 < (Fintype.card code201.Vertex - 6) * codeC code201 :=
  MostafaFinal.strict_of_compact code201 adj201 witness201 scaled201 1
    adjChecked201.symm bfsRaw201 scoresRaw201 marginRaw201

private theorem decoded201 : decodeKey 4 [16, 288, 293, 561, 820] = some code201 := by
  have hserial : serialCode code201 = [16, 288, 293, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code201 (by decide) (by decide +kernel)

private def code202 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 2, 3].get⟩
private def adj202 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 10], [9, 11, 13], [1, 5], [4, 6], [5, 7], [6, 10], [2, 9], [3, 8], [2, 7], [3, 12], [11, 13], [3, 12]]
private def witness202 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (3, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (8, 2), (8, 2), (7, 2), (4, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled202 : Vector Nat 14 := #v[0, 54, 94, 61, 22, 8, 6, 18, 80, 72, 32, 11, 1, 11]
private def vertices202 : Vector code202.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code202.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code202.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code202.extra 4))⟩]
private def edges202 : List (code202.Vertex × code202.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code202.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code202.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code202.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code202.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code202.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code202.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code202.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code202.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code202.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code202.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code202.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code202.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code202.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw202 : bfsCheck 14 (adjData adj202) (witnessData witness202) = true :=
  Eq.refl true
private theorem scoresRaw202 : scoresCheck 14 2 (witnessData witness202) scaled202.toList = true :=
  Eq.refl true
private theorem marginRaw202 : marginCheck 14 (adjData adj202) scaled202.toList = true :=
  Eq.refl true
private theorem increasingRaw202 : increasing (vertices202.toList.map (vertexKey code202)) = true :=
  Eq.refl true
private theorem edgesRaw202 : ((orderedEdges code202) == edges202) = true :=
  Eq.refl true
private theorem adjRaw202 :
    ((predecessorsFrom code202 vertices202 edges202).toList == adj202.toList) = true :=
  Eq.refl true

private theorem adjChecked202 :
    (letI := codeOrder code202; indexedPredecessors code202.graph) = adj202 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code202 vertices202 increasingRaw202,
    beq_iff_eq.mp edgesRaw202]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw202)

private theorem strict202 :
    4 * codeD code202 < (Fintype.card code202.Vertex - 6) * codeC code202 :=
  MostafaFinal.strict_of_compact code202 adj202 witness202 scaled202 2
    adjChecked202.symm bfsRaw202 scoresRaw202 marginRaw202

private theorem decoded202 : decodeKey 4 [16, 288, 293, 562, 819] = some code202 := by
  have hserial : serialCode code202 = [16, 288, 293, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code202 (by decide) (by decide +kernel)

private def code203 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 6, 0, 4].get⟩
private def adj203 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 13], [2, 9, 12], [1, 5], [4, 6], [5, 7], [6, 8], [7, 13], [3, 10], [9, 11], [10, 12], [3, 11], [2, 8]]
private def witness203 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 2)], #v[(4, 1), (3, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 2), (7, 2), (6, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1)]]
private def scaled203 : Vector Nat 14 := #v[0, 58, 94, 74, 29, 17, 10, 14, 25, 20, 2, 2, 20, 37]
private def vertices203 : Vector code203.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code203.extra 2))⟩]
private def edges203 : List (code203.Vertex × code203.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code203.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code203.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code203.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code203.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw203 : bfsCheck 14 (adjData adj203) (witnessData witness203) = true :=
  Eq.refl true
private theorem scoresRaw203 : scoresCheck 14 2 (witnessData witness203) scaled203.toList = true :=
  Eq.refl true
private theorem marginRaw203 : marginCheck 14 (adjData adj203) scaled203.toList = true :=
  Eq.refl true
private theorem increasingRaw203 : increasing (vertices203.toList.map (vertexKey code203)) = true :=
  Eq.refl true
private theorem edgesRaw203 : ((orderedEdges code203) == edges203) = true :=
  Eq.refl true
private theorem adjRaw203 :
    ((predecessorsFrom code203 vertices203 edges203).toList == adj203.toList) = true :=
  Eq.refl true

private theorem adjChecked203 :
    (letI := codeOrder code203; indexedPredecessors code203.graph) = adj203 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code203 vertices203 increasingRaw203,
    beq_iff_eq.mp edgesRaw203]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw203)

private theorem strict203 :
    4 * codeD code203 < (Fintype.card code203.Vertex - 6) * codeC code203 :=
  MostafaFinal.strict_of_compact code203 adj203 witness203 scaled203 2
    adjChecked203.symm bfsRaw203 scoresRaw203 marginRaw203

private theorem decoded203 : decodeKey 4 [16, 288, 294, 560, 820] = some code203 := by
  have hserial : serialCode code203 = [16, 288, 294, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code203 (by decide) (by decide +kernel)

private def code204 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 6, 1, 3].get⟩
private def adj204 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 13], [8, 10, 12], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 13], [3, 11], [10, 12], [3, 11], [2, 9]]
private def witness204 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 2)], #v[(4, 1), (3, 1), (4, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (7, 2), (8, 4), (7, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 2), (8, 4), (7, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1)]]
private def scaled204 : Vector Nat 14 := #v[0, 116, 188, 122, 58, 34, 20, 28, 144, 50, 22, 2, 22, 74]
private def vertices204 : Vector code204.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code204.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code204.extra 2))⟩]
private def edges204 : List (code204.Vertex × code204.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code204.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code204.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code204.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code204.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code204.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw204 : bfsCheck 14 (adjData adj204) (witnessData witness204) = true :=
  Eq.refl true
private theorem scoresRaw204 : scoresCheck 14 4 (witnessData witness204) scaled204.toList = true :=
  Eq.refl true
private theorem marginRaw204 : marginCheck 14 (adjData adj204) scaled204.toList = true :=
  Eq.refl true
private theorem increasingRaw204 : increasing (vertices204.toList.map (vertexKey code204)) = true :=
  Eq.refl true
private theorem edgesRaw204 : ((orderedEdges code204) == edges204) = true :=
  Eq.refl true
private theorem adjRaw204 :
    ((predecessorsFrom code204 vertices204 edges204).toList == adj204.toList) = true :=
  Eq.refl true

private theorem adjChecked204 :
    (letI := codeOrder code204; indexedPredecessors code204.graph) = adj204 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code204 vertices204 increasingRaw204,
    beq_iff_eq.mp edgesRaw204]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw204)

private theorem strict204 :
    4 * codeD code204 < (Fintype.card code204.Vertex - 6) * codeC code204 :=
  MostafaFinal.strict_of_compact code204 adj204 witness204 scaled204 4
    adjChecked204.symm bfsRaw204 scoresRaw204 marginRaw204

private theorem decoded204 : decodeKey 4 [16, 288, 294, 561, 819] = some code204 := by
  have hserial : serialCode code204 = [16, 288, 294, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code204 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 293, 560, 821],
  [16, 288, 293, 561, 820],
  [16, 288, 293, 562, 819],
  [16, 288, 294, 560, 820],
  [16, 288, 294, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code200, code201, code202, code203, code204] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded200, decoded201, decoded202, decoded203, decoded204]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict200
  · exact strict201
  · exact strict202
  · exact strict203
  · exact strict204

end ScoreK4From0200To0205
