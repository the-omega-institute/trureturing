/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0325To0330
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

namespace ScoreK4From0325To0330

private def code325 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 4, 5].get⟩
private def adj325 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 6], [9, 10, 14], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [3, 8], [3, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness325 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (7, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(3, 2), (2, 2), (1, 1), (6, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (2, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 2), (9, 2), (8, 2), (3, 2), (10, 4), (9, 2), (7, 2), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (2, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled325 : Vector Nat 15 := #v[0, 74, 164, 188, 4, 22, 180, 192, 196, 192, 62, 26, 8, 26, 62]
private def vertices325 : Vector code325.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code325.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code325.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code325.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code325.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code325.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code325.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code325.extra 4))⟩]
private def edges325 : List (code325.Vertex × code325.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code325.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code325.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code325.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code325.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code325.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code325.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code325.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code325.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code325.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code325.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code325.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code325.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code325.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code325.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code325.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code325.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code325.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code325.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw325 : bfsCheck 15 (adjData adj325) (witnessData witness325) = true :=
  Eq.refl true
private theorem scoresRaw325 : scoresCheck 15 4 (witnessData witness325) scaled325.toList = true :=
  Eq.refl true
private theorem marginRaw325 : marginCheck 15 (adjData adj325) scaled325.toList = true :=
  Eq.refl true
private theorem increasingRaw325 : increasing (vertices325.toList.map (vertexKey code325)) = true :=
  Eq.refl true
private theorem edgesRaw325 : ((orderedEdges code325) == edges325) = true :=
  Eq.refl true
private theorem adjRaw325 :
    ((predecessorsFrom code325 vertices325 edges325).toList == adj325.toList) = true :=
  Eq.refl true

private theorem adjChecked325 :
    (letI := codeOrder code325; indexedPredecessors code325.graph) = adj325 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code325 vertices325 increasingRaw325,
    beq_iff_eq.mp edgesRaw325]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw325)

private theorem strict325 :
    4 * codeD code325 < (Fintype.card code325.Vertex - 6) * codeC code325 :=
  MostafaFinal.strict_of_compact code325 adj325 witness325 scaled325 4
    adjChecked325.symm bfsRaw325 scoresRaw325 marginRaw325

private theorem decoded325 : decodeKey 4 [16, 288, 290, 564, 821] = some code325 := by
  have hserial : serialCode code325 = [16, 288, 290, 564, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code325 (by decide) (by decide +kernel)

private def code326 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 5, 4].get⟩
private def adj326 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 6], [10, 11, 14], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9], [3, 12], [11, 13], [12, 14], [3, 13]]
private def witness326 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (8, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (7, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (6, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(8, 1), (7, 1), (6, 1), (0, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (8, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(3, 2), (2, 2), (1, 1), (7, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (1, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (8, 1), (2, 1), (10, 2), (9, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (8, 1), (2, 1), (10, 2), (9, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (1, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled326 : Vector Nat 15 := #v[0, 37, 82, 82, 2, 11, 90, 96, 98, 96, 90, 22, 2, 2, 22]
private def vertices326 : Vector code326.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code326.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code326.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code326.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code326.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code326.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code326.extra 4))⟩]
private def edges326 : List (code326.Vertex × code326.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code326.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code326.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code326.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code326.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code326.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code326.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code326.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code326.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code326.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code326.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code326.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code326.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code326.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code326.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code326.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code326.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code326.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw326 : bfsCheck 15 (adjData adj326) (witnessData witness326) = true :=
  Eq.refl true
private theorem scoresRaw326 : scoresCheck 15 2 (witnessData witness326) scaled326.toList = true :=
  Eq.refl true
private theorem marginRaw326 : marginCheck 15 (adjData adj326) scaled326.toList = true :=
  Eq.refl true
private theorem increasingRaw326 : increasing (vertices326.toList.map (vertexKey code326)) = true :=
  Eq.refl true
private theorem edgesRaw326 : ((orderedEdges code326) == edges326) = true :=
  Eq.refl true
private theorem adjRaw326 :
    ((predecessorsFrom code326 vertices326 edges326).toList == adj326.toList) = true :=
  Eq.refl true

private theorem adjChecked326 :
    (letI := codeOrder code326; indexedPredecessors code326.graph) = adj326 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code326 vertices326 increasingRaw326,
    beq_iff_eq.mp edgesRaw326]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw326)

private theorem strict326 :
    4 * codeD code326 < (Fintype.card code326.Vertex - 6) * codeC code326 :=
  MostafaFinal.strict_of_compact code326 adj326 witness326 scaled326 2
    adjChecked326.symm bfsRaw326 scoresRaw326 marginRaw326

private theorem decoded326 : decodeKey 4 [16, 288, 290, 565, 820] = some code326 := by
  have hserial : serialCode code326 = [16, 288, 290, 565, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code326 (by decide) (by decide +kernel)

private def code327 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 6, 3].get⟩
private def adj327 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 6], [11, 13, 14], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 14], [3, 12], [11, 13], [3, 12], [3, 10]]
private def witness327 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (9, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (10, 1), (11, 2), (10, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (8, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (9, 1), (10, 2), (9, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (7, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (8, 1), (9, 2), (8, 1), (6, 1)], #v[(9, 1), (8, 1), (7, 1), (0, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (9, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (10, 2), (11, 4), (10, 2), (8, 2)], #v[(3, 2), (2, 2), (1, 1), (8, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (9, 1), (10, 2), (9, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(10, 1), (9, 1), (8, 1), (1, 1), (10, 2), (9, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1)], #v[(11, 2), (10, 2), (9, 2), (2, 2), (11, 4), (10, 2), (8, 2), (7, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2)], #v[(10, 1), (9, 1), (8, 1), (1, 1), (10, 2), (9, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled327 : Vector Nat 15 := #v[0, 74, 164, 134, 4, 22, 180, 192, 196, 192, 180, 24, 2, 24, 160]
private def vertices327 : Vector code327.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code327.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code327.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code327.extra 4))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code327.extra 3))⟩]
private def edges327 : List (code327.Vertex × code327.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code327.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code327.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code327.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code327.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code327.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code327.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code327.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code327.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code327.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code327.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code327.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code327.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code327.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code327.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw327 : bfsCheck 15 (adjData adj327) (witnessData witness327) = true :=
  Eq.refl true
private theorem scoresRaw327 : scoresCheck 15 4 (witnessData witness327) scaled327.toList = true :=
  Eq.refl true
private theorem marginRaw327 : marginCheck 15 (adjData adj327) scaled327.toList = true :=
  Eq.refl true
private theorem increasingRaw327 : increasing (vertices327.toList.map (vertexKey code327)) = true :=
  Eq.refl true
private theorem edgesRaw327 : ((orderedEdges code327) == edges327) = true :=
  Eq.refl true
private theorem adjRaw327 :
    ((predecessorsFrom code327 vertices327 edges327).toList == adj327.toList) = true :=
  Eq.refl true

private theorem adjChecked327 :
    (letI := codeOrder code327; indexedPredecessors code327.graph) = adj327 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code327 vertices327 increasingRaw327,
    beq_iff_eq.mp edgesRaw327]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw327)

private theorem strict327 :
    4 * codeD code327 < (Fintype.card code327.Vertex - 6) * codeC code327 :=
  MostafaFinal.strict_of_compact code327 adj327 witness327 scaled327 4
    adjChecked327.symm bfsRaw327 scoresRaw327 marginRaw327

private theorem decoded327 : decodeKey 4 [16, 288, 290, 566, 819] = some code327 := by
  have hserial : serialCode code327 = [16, 288, 290, 566, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code327 (by decide) (by decide +kernel)

private def code328 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 0, 8].get⟩
private def adj328 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 7, 14], [1, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness328 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled328 : Vector Nat 15 := #v[0, 23, 47, 54, 2, 1, 10, 24, 18, 12, 6, 6, 12, 18, 24]
private def vertices328 : Vector code328.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code328.extra 4))⟩]
private def edges328 : List (code328.Vertex × code328.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code328.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code328.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code328.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code328.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code328.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code328.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code328.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code328.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code328.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code328.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code328.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code328.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw328 : bfsCheck 15 (adjData adj328) (witnessData witness328) = true :=
  Eq.refl true
private theorem scoresRaw328 : scoresCheck 15 1 (witnessData witness328) scaled328.toList = true :=
  Eq.refl true
private theorem marginRaw328 : marginCheck 15 (adjData adj328) scaled328.toList = true :=
  Eq.refl true
private theorem increasingRaw328 : increasing (vertices328.toList.map (vertexKey code328)) = true :=
  Eq.refl true
private theorem edgesRaw328 : ((orderedEdges code328) == edges328) = true :=
  Eq.refl true
private theorem adjRaw328 :
    ((predecessorsFrom code328 vertices328 edges328).toList == adj328.toList) = true :=
  Eq.refl true

private theorem adjChecked328 :
    (letI := codeOrder code328; indexedPredecessors code328.graph) = adj328 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code328 vertices328 increasingRaw328,
    beq_iff_eq.mp edgesRaw328]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw328)

private theorem strict328 :
    4 * codeD code328 < (Fintype.card code328.Vertex - 6) * codeC code328 :=
  MostafaFinal.strict_of_compact code328 adj328 witness328 scaled328 1
    adjChecked328.symm bfsRaw328 scoresRaw328 marginRaw328

private theorem decoded328 : decodeKey 4 [16, 288, 291, 560, 824] = some code328 := by
  have hserial : serialCode code328 = [16, 288, 291, 560, 824] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code328 (by decide) (by decide +kernel)

private def code329 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 1, 7].get⟩
private def adj329 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 7], [7, 8, 14], [1, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness329 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 1), (7, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (8, 2), (8, 2), (7, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 1), (7, 1), (6, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled329 : Vector Nat 15 := #v[0, 46, 94, 107, 4, 2, 20, 96, 44, 30, 16, 9, 16, 30, 44]
private def vertices329 : Vector code329.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code329.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code329.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code329.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code329.extra 4))⟩]
private def edges329 : List (code329.Vertex × code329.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code329.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code329.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code329.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code329.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code329.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code329.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code329.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code329.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code329.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code329.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code329.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code329.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code329.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code329.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code329.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw329 : bfsCheck 15 (adjData adj329) (witnessData witness329) = true :=
  Eq.refl true
private theorem scoresRaw329 : scoresCheck 15 2 (witnessData witness329) scaled329.toList = true :=
  Eq.refl true
private theorem marginRaw329 : marginCheck 15 (adjData adj329) scaled329.toList = true :=
  Eq.refl true
private theorem increasingRaw329 : increasing (vertices329.toList.map (vertexKey code329)) = true :=
  Eq.refl true
private theorem edgesRaw329 : ((orderedEdges code329) == edges329) = true :=
  Eq.refl true
private theorem adjRaw329 :
    ((predecessorsFrom code329 vertices329 edges329).toList == adj329.toList) = true :=
  Eq.refl true

private theorem adjChecked329 :
    (letI := codeOrder code329; indexedPredecessors code329.graph) = adj329 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code329 vertices329 increasingRaw329,
    beq_iff_eq.mp edgesRaw329]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw329)

private theorem strict329 :
    4 * codeD code329 < (Fintype.card code329.Vertex - 6) * codeC code329 :=
  MostafaFinal.strict_of_compact code329 adj329 witness329 scaled329 2
    adjChecked329.symm bfsRaw329 scoresRaw329 marginRaw329

private theorem decoded329 : decodeKey 4 [16, 288, 291, 561, 823] = some code329 := by
  have hserial : serialCode code329 = [16, 288, 291, 561, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code329 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 290, 564, 821],
  [16, 288, 290, 565, 820],
  [16, 288, 290, 566, 819],
  [16, 288, 291, 560, 824],
  [16, 288, 291, 561, 823]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code325, code326, code327, code328, code329] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded325, decoded326, decoded327, decoded328, decoded329]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict325
  · exact strict326
  · exact strict327
  · exact strict328
  · exact strict329

end ScoreK4From0325To0330
