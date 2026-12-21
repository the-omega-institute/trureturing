/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0170To0175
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

namespace ScoreK4From0170To0175

private def code170 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 0, 5].get⟩
private def adj170 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 7], [2, 4], [4, 8, 12], [2, 4], [6, 9], [8, 10], [9, 11], [10, 12], [6, 11]]
private def witness170 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (4, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (6, 4), (7, 4), (4, 2), (5, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled170 : Vector Nat 13 := #v[0, 44, 110, 80, 146, 56, 148, 56, 50, 22, 8, 22, 50]
private def vertices170 : Vector code170.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code170.extra 4))⟩]
private def edges170 : List (code170.Vertex × code170.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code170.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw170 : bfsCheck 13 (adjData adj170) (witnessData witness170) = true :=
  Eq.refl true
private theorem scoresRaw170 : scoresCheck 13 4 (witnessData witness170) scaled170.toList = true :=
  Eq.refl true
private theorem marginRaw170 : marginCheck 13 (adjData adj170) scaled170.toList = true :=
  Eq.refl true
private theorem increasingRaw170 : increasing (vertices170.toList.map (vertexKey code170)) = true :=
  Eq.refl true
private theorem edgesRaw170 : ((orderedEdges code170) == edges170) = true :=
  Eq.refl true
private theorem adjRaw170 :
    ((predecessorsFrom code170 vertices170 edges170).toList == adj170.toList) = true :=
  Eq.refl true

private theorem adjChecked170 :
    (letI := codeOrder code170; indexedPredecessors code170.graph) = adj170 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code170 vertices170 increasingRaw170,
    beq_iff_eq.mp edgesRaw170]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw170)

private theorem strict170 :
    4 * codeD code170 < (Fintype.card code170.Vertex - 6) * codeC code170 :=
  MostafaFinal.strict_of_compact code170 adj170 witness170 scaled170 4
    adjChecked170.symm bfsRaw170 scoresRaw170 marginRaw170

private theorem decoded170 : decodeKey 4 [18, 289, 289, 560, 821] = some code170 := by
  have hserial : serialCode code170 = [18, 289, 289, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code170 (by decide) (by decide +kernel)

private def code171 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 1, 4].get⟩
private def adj171 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [8, 9, 12], [2, 4], [4, 6], [6, 10], [9, 11], [10, 12], [6, 11]]
private def witness171 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (7, 2), (4, 1), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled171 : Vector Nat 13 := #v[0, 22, 55, 40, 73, 28, 66, 28, 70, 18, 2, 2, 18]
private def vertices171 : Vector code171.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code171.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code171.extra 4))⟩]
private def edges171 : List (code171.Vertex × code171.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code171.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code171.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code171.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw171 : bfsCheck 13 (adjData adj171) (witnessData witness171) = true :=
  Eq.refl true
private theorem scoresRaw171 : scoresCheck 13 2 (witnessData witness171) scaled171.toList = true :=
  Eq.refl true
private theorem marginRaw171 : marginCheck 13 (adjData adj171) scaled171.toList = true :=
  Eq.refl true
private theorem increasingRaw171 : increasing (vertices171.toList.map (vertexKey code171)) = true :=
  Eq.refl true
private theorem edgesRaw171 : ((orderedEdges code171) == edges171) = true :=
  Eq.refl true
private theorem adjRaw171 :
    ((predecessorsFrom code171 vertices171 edges171).toList == adj171.toList) = true :=
  Eq.refl true

private theorem adjChecked171 :
    (letI := codeOrder code171; indexedPredecessors code171.graph) = adj171 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code171 vertices171 increasingRaw171,
    beq_iff_eq.mp edgesRaw171]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw171)

private theorem strict171 :
    4 * codeD code171 < (Fintype.card code171.Vertex - 6) * codeC code171 :=
  MostafaFinal.strict_of_compact code171 adj171 witness171 scaled171 2
    adjChecked171.symm bfsRaw171 scoresRaw171 marginRaw171

private theorem decoded171 : decodeKey 4 [18, 289, 289, 561, 820] = some code171 := by
  have hserial : serialCode code171 = [18, 289, 289, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code171 (by decide) (by decide +kernel)

private def code172 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 2, 3].get⟩
private def adj172 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [9, 10, 12], [2, 4], [4, 9], [6, 8], [6, 11], [10, 12], [6, 11]]
private def witness172 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (8, 2), (4, 1), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (7, 4), (8, 4), (5, 2), (6, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled172 : Vector Nat 13 := #v[0, 44, 110, 80, 146, 56, 110, 56, 140, 128, 20, 2, 20]
private def vertices172 : Vector code172.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code172.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code172.extra 4))⟩]
private def edges172 : List (code172.Vertex × code172.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code172.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code172.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code172.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code172.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code172.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw172 : bfsCheck 13 (adjData adj172) (witnessData witness172) = true :=
  Eq.refl true
private theorem scoresRaw172 : scoresCheck 13 4 (witnessData witness172) scaled172.toList = true :=
  Eq.refl true
private theorem marginRaw172 : marginCheck 13 (adjData adj172) scaled172.toList = true :=
  Eq.refl true
private theorem increasingRaw172 : increasing (vertices172.toList.map (vertexKey code172)) = true :=
  Eq.refl true
private theorem edgesRaw172 : ((orderedEdges code172) == edges172) = true :=
  Eq.refl true
private theorem adjRaw172 :
    ((predecessorsFrom code172 vertices172 edges172).toList == adj172.toList) = true :=
  Eq.refl true

private theorem adjChecked172 :
    (letI := codeOrder code172; indexedPredecessors code172.graph) = adj172 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code172 vertices172 increasingRaw172,
    beq_iff_eq.mp edgesRaw172]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw172)

private theorem strict172 :
    4 * codeD code172 < (Fintype.card code172.Vertex - 6) * codeC code172 :=
  MostafaFinal.strict_of_compact code172 adj172 witness172 scaled172 4
    adjChecked172.symm bfsRaw172 scoresRaw172 marginRaw172

private theorem decoded172 : decodeKey 4 [18, 289, 289, 562, 819] = some code172 := by
  have hserial : serialCode code172 = [18, 289, 289, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code172 (by decide) (by decide +kernel)

private def code173 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 0, 4].get⟩
private def adj173 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 9, 12], [2, 8], [4, 7], [6, 10], [9, 11], [10, 12], [6, 11]]
private def witness173 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled173 : Vector Nat 13 := #v[0, 11, 28, 20, 36, 24, 33, 4, 6, 9, 1, 1, 9]
private def vertices173 : Vector code173.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code173.extra 4))⟩]
private def edges173 : List (code173.Vertex × code173.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code173.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code173.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code173.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code173.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw173 : bfsCheck 13 (adjData adj173) (witnessData witness173) = true :=
  Eq.refl true
private theorem scoresRaw173 : scoresCheck 13 1 (witnessData witness173) scaled173.toList = true :=
  Eq.refl true
private theorem marginRaw173 : marginCheck 13 (adjData adj173) scaled173.toList = true :=
  Eq.refl true
private theorem increasingRaw173 : increasing (vertices173.toList.map (vertexKey code173)) = true :=
  Eq.refl true
private theorem edgesRaw173 : ((orderedEdges code173) == edges173) = true :=
  Eq.refl true
private theorem adjRaw173 :
    ((predecessorsFrom code173 vertices173 edges173).toList == adj173.toList) = true :=
  Eq.refl true

private theorem adjChecked173 :
    (letI := codeOrder code173; indexedPredecessors code173.graph) = adj173 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code173 vertices173 increasingRaw173,
    beq_iff_eq.mp edgesRaw173]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw173)

private theorem strict173 :
    4 * codeD code173 < (Fintype.card code173.Vertex - 6) * codeC code173 :=
  MostafaFinal.strict_of_compact code173 adj173 witness173 scaled173 1
    adjChecked173.symm bfsRaw173 scoresRaw173 marginRaw173

private theorem decoded173 : decodeKey 4 [18, 289, 290, 560, 820] = some code173 := by
  have hserial : serialCode code173 = [18, 289, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code173 (by decide) (by decide +kernel)

private def code174 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 1, 3].get⟩
private def adj174 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [9, 10, 12], [2, 8], [4, 7], [4, 6], [6, 11], [10, 12], [6, 11]]
private def witness174 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 2), (5, 2), (2, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled174 : Vector Nat 13 := #v[0, 22, 56, 40, 72, 48, 55, 8, 12, 64, 10, 1, 10]
private def vertices174 : Vector code174.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code174.extra 4))⟩]
private def edges174 : List (code174.Vertex × code174.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code174.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code174.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code174.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code174.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code174.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code174.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw174 : bfsCheck 13 (adjData adj174) (witnessData witness174) = true :=
  Eq.refl true
private theorem scoresRaw174 : scoresCheck 13 2 (witnessData witness174) scaled174.toList = true :=
  Eq.refl true
private theorem marginRaw174 : marginCheck 13 (adjData adj174) scaled174.toList = true :=
  Eq.refl true
private theorem increasingRaw174 : increasing (vertices174.toList.map (vertexKey code174)) = true :=
  Eq.refl true
private theorem edgesRaw174 : ((orderedEdges code174) == edges174) = true :=
  Eq.refl true
private theorem adjRaw174 :
    ((predecessorsFrom code174 vertices174 edges174).toList == adj174.toList) = true :=
  Eq.refl true

private theorem adjChecked174 :
    (letI := codeOrder code174; indexedPredecessors code174.graph) = adj174 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code174 vertices174 increasingRaw174,
    beq_iff_eq.mp edgesRaw174]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw174)

private theorem strict174 :
    4 * codeD code174 < (Fintype.card code174.Vertex - 6) * codeC code174 :=
  MostafaFinal.strict_of_compact code174 adj174 witness174 scaled174 2
    adjChecked174.symm bfsRaw174 scoresRaw174 marginRaw174

private theorem decoded174 : decodeKey 4 [18, 289, 290, 561, 819] = some code174 := by
  have hserial : serialCode code174 = [18, 289, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code174 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 289, 289, 560, 821],
  [18, 289, 289, 561, 820],
  [18, 289, 289, 562, 819],
  [18, 289, 290, 560, 820],
  [18, 289, 290, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code170, code171, code172, code173, code174] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded170, decoded171, decoded172, decoded173, decoded174]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict170
  · exact strict171
  · exact strict172
  · exact strict173
  · exact strict174

end ScoreK4From0170To0175
