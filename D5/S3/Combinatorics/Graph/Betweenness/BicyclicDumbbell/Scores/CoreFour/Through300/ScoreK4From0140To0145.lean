/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0140To0145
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

namespace ScoreK4From0140To0145

private def code140 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 3, 3, 0, 3].get⟩
private def adj140 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 7], [4, 6, 9], [1, 5], [2, 10, 12], [3, 6], [2, 5], [1, 8], [7, 9], [2, 8], [4, 11], [10, 12], [4, 11]]
private def witness140 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (3, 2), (6, 2), (2, 2), (5, 2), (4, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled140 : Vector Nat 13 := #v[0, 62, 146, 44, 110, 56, 68, 44, 56, 68, 20, 2, 20]
private def vertices140 : Vector code140.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code140.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code140.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code140.extra 4))⟩]
private def edges140 : List (code140.Vertex × code140.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code140.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code140.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code140.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code140.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code140.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code140.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code140.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code140.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw140 : bfsCheck 13 (adjData adj140) (witnessData witness140) = true :=
  Eq.refl true
private theorem scoresRaw140 : scoresCheck 13 4 (witnessData witness140) scaled140.toList = true :=
  Eq.refl true
private theorem marginRaw140 : marginCheck 13 (adjData adj140) scaled140.toList = true :=
  Eq.refl true
private theorem increasingRaw140 : increasing (vertices140.toList.map (vertexKey code140)) = true :=
  Eq.refl true
private theorem edgesRaw140 : ((orderedEdges code140) == edges140) = true :=
  Eq.refl true
private theorem adjRaw140 :
    ((predecessorsFrom code140 vertices140 edges140).toList == adj140.toList) = true :=
  Eq.refl true

private theorem adjChecked140 :
    (letI := codeOrder code140; indexedPredecessors code140.graph) = adj140 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code140 vertices140 increasingRaw140,
    beq_iff_eq.mp edgesRaw140]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw140)

private theorem strict140 :
    4 * codeD code140 < (Fintype.card code140.Vertex - 6) * codeC code140 :=
  MostafaFinal.strict_of_compact code140 adj140 witness140 scaled140 4
    adjChecked140.symm bfsRaw140 scoresRaw140 marginRaw140

private theorem decoded140 : decodeKey 4 [16, 291, 291, 560, 819] = some code140 := by
  have hserial : serialCode code140 = [16, 291, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code140 (by decide) (by decide +kernel)

private def code141 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 0, 6].get⟩
private def adj141 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 7, 12], [2, 6], [3, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness141 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled141 : Vector Nat 13 := #v[0, 22, 48, 73, 78, 3, 8, 30, 18, 6, 6, 18, 30]
private def vertices141 : Vector code141.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code141.extra 4))⟩]
private def edges141 : List (code141.Vertex × code141.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code141.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code141.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw141 : bfsCheck 13 (adjData adj141) (witnessData witness141) = true :=
  Eq.refl true
private theorem scoresRaw141 : scoresCheck 13 2 (witnessData witness141) scaled141.toList = true :=
  Eq.refl true
private theorem marginRaw141 : marginCheck 13 (adjData adj141) scaled141.toList = true :=
  Eq.refl true
private theorem increasingRaw141 : increasing (vertices141.toList.map (vertexKey code141)) = true :=
  Eq.refl true
private theorem edgesRaw141 : ((orderedEdges code141) == edges141) = true :=
  Eq.refl true
private theorem adjRaw141 :
    ((predecessorsFrom code141 vertices141 edges141).toList == adj141.toList) = true :=
  Eq.refl true

private theorem adjChecked141 :
    (letI := codeOrder code141; indexedPredecessors code141.graph) = adj141 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code141 vertices141 increasingRaw141,
    beq_iff_eq.mp edgesRaw141]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw141)

private theorem strict141 :
    4 * codeD code141 < (Fintype.card code141.Vertex - 6) * codeC code141 :=
  MostafaFinal.strict_of_compact code141 adj141 witness141 scaled141 2
    adjChecked141.symm bfsRaw141 scoresRaw141 marginRaw141

private theorem decoded141 : decodeKey 4 [17, 288, 290, 560, 822] = some code141 := by
  have hserial : serialCode code141 = [17, 288, 290, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code141 (by decide) (by decide +kernel)

private def code142 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 1, 5].get⟩
private def adj142 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [7, 8, 12], [2, 6], [3, 5], [3, 4], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness142 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (3, 2), (7, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled142 : Vector Nat 13 := #v[0, 44, 96, 146, 148, 6, 16, 144, 50, 22, 8, 22, 50]
private def vertices142 : Vector code142.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code142.extra 4))⟩]
private def edges142 : List (code142.Vertex × code142.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code142.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code142.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code142.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code142.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code142.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code142.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code142.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code142.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw142 : bfsCheck 13 (adjData adj142) (witnessData witness142) = true :=
  Eq.refl true
private theorem scoresRaw142 : scoresCheck 13 4 (witnessData witness142) scaled142.toList = true :=
  Eq.refl true
private theorem marginRaw142 : marginCheck 13 (adjData adj142) scaled142.toList = true :=
  Eq.refl true
private theorem increasingRaw142 : increasing (vertices142.toList.map (vertexKey code142)) = true :=
  Eq.refl true
private theorem edgesRaw142 : ((orderedEdges code142) == edges142) = true :=
  Eq.refl true
private theorem adjRaw142 :
    ((predecessorsFrom code142 vertices142 edges142).toList == adj142.toList) = true :=
  Eq.refl true

private theorem adjChecked142 :
    (letI := codeOrder code142; indexedPredecessors code142.graph) = adj142 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code142 vertices142 increasingRaw142,
    beq_iff_eq.mp edgesRaw142]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw142)

private theorem strict142 :
    4 * codeD code142 < (Fintype.card code142.Vertex - 6) * codeC code142 :=
  MostafaFinal.strict_of_compact code142 adj142 witness142 scaled142 4
    adjChecked142.symm bfsRaw142 scoresRaw142 marginRaw142

private theorem decoded142 : decodeKey 4 [17, 288, 290, 561, 821] = some code142 := by
  have hserial : serialCode code142 = [17, 288, 290, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code142 (by decide) (by decide +kernel)

private def code143 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 2, 4].get⟩
private def adj143 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [8, 9, 12], [2, 6], [3, 5], [3, 8], [4, 7], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness143 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled143 : Vector Nat 13 := #v[0, 22, 48, 73, 66, 3, 8, 72, 70, 18, 2, 2, 18]
private def vertices143 : Vector code143.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code143.extra 4))⟩]
private def edges143 : List (code143.Vertex × code143.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code143.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code143.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code143.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code143.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code143.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code143.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code143.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw143 : bfsCheck 13 (adjData adj143) (witnessData witness143) = true :=
  Eq.refl true
private theorem scoresRaw143 : scoresCheck 13 2 (witnessData witness143) scaled143.toList = true :=
  Eq.refl true
private theorem marginRaw143 : marginCheck 13 (adjData adj143) scaled143.toList = true :=
  Eq.refl true
private theorem increasingRaw143 : increasing (vertices143.toList.map (vertexKey code143)) = true :=
  Eq.refl true
private theorem edgesRaw143 : ((orderedEdges code143) == edges143) = true :=
  Eq.refl true
private theorem adjRaw143 :
    ((predecessorsFrom code143 vertices143 edges143).toList == adj143.toList) = true :=
  Eq.refl true

private theorem adjChecked143 :
    (letI := codeOrder code143; indexedPredecessors code143.graph) = adj143 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code143 vertices143 increasingRaw143,
    beq_iff_eq.mp edgesRaw143]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw143)

private theorem strict143 :
    4 * codeD code143 < (Fintype.card code143.Vertex - 6) * codeC code143 :=
  MostafaFinal.strict_of_compact code143 adj143 witness143 scaled143 2
    adjChecked143.symm bfsRaw143 scoresRaw143 marginRaw143

private theorem decoded143 : decodeKey 4 [17, 288, 290, 562, 820] = some code143 := by
  have hserial : serialCode code143 = [17, 288, 290, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code143 (by decide) (by decide +kernel)

private def code144 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 3, 3].get⟩
private def adj144 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [9, 10, 12], [2, 6], [3, 5], [3, 8], [7, 9], [4, 8], [4, 11], [10, 12], [4, 11]]
private def witness144 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (6, 2), (2, 2), (8, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled144 : Vector Nat 13 := #v[0, 44, 96, 146, 110, 6, 16, 144, 140, 128, 20, 2, 20]
private def vertices144 : Vector code144.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code144.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code144.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code144.extra 4))⟩]
private def edges144 : List (code144.Vertex × code144.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code144.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code144.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code144.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code144.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code144.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code144.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code144.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code144.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw144 : bfsCheck 13 (adjData adj144) (witnessData witness144) = true :=
  Eq.refl true
private theorem scoresRaw144 : scoresCheck 13 4 (witnessData witness144) scaled144.toList = true :=
  Eq.refl true
private theorem marginRaw144 : marginCheck 13 (adjData adj144) scaled144.toList = true :=
  Eq.refl true
private theorem increasingRaw144 : increasing (vertices144.toList.map (vertexKey code144)) = true :=
  Eq.refl true
private theorem edgesRaw144 : ((orderedEdges code144) == edges144) = true :=
  Eq.refl true
private theorem adjRaw144 :
    ((predecessorsFrom code144 vertices144 edges144).toList == adj144.toList) = true :=
  Eq.refl true

private theorem adjChecked144 :
    (letI := codeOrder code144; indexedPredecessors code144.graph) = adj144 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code144 vertices144 increasingRaw144,
    beq_iff_eq.mp edgesRaw144]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw144)

private theorem strict144 :
    4 * codeD code144 < (Fintype.card code144.Vertex - 6) * codeC code144 :=
  MostafaFinal.strict_of_compact code144 adj144 witness144 scaled144 4
    adjChecked144.symm bfsRaw144 scoresRaw144 marginRaw144

private theorem decoded144 : decodeKey 4 [17, 288, 290, 563, 819] = some code144 := by
  have hserial : serialCode code144 = [17, 288, 290, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code144 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 291, 291, 560, 819],
  [17, 288, 290, 560, 822],
  [17, 288, 290, 561, 821],
  [17, 288, 290, 562, 820],
  [17, 288, 290, 563, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code140, code141, code142, code143, code144] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded140, decoded141, decoded142, decoded143, decoded144]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict140
  · exact strict141
  · exact strict142
  · exact strict143
  · exact strict144

end ScoreK4From0140To0145
