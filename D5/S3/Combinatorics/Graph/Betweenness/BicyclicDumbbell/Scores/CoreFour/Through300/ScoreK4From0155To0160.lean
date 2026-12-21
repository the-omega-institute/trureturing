/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0155To0160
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

namespace ScoreK4From0155To0160

private def code155 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 0, 5].get⟩
private def adj155 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 8, 12], [2, 7], [3, 6], [5, 9], [8, 10], [9, 11], [10, 12], [5, 11]]
private def witness155 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled155 : Vector Nat 13 := #v[0, 22, 42, 74, 42, 74, 6, 14, 25, 11, 4, 11, 25]
private def vertices155 : Vector code155.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code155.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code155.extra 4))⟩]
private def edges155 : List (code155.Vertex × code155.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code155.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code155.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code155.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code155.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw155 : bfsCheck 13 (adjData adj155) (witnessData witness155) = true :=
  Eq.refl true
private theorem scoresRaw155 : scoresCheck 13 2 (witnessData witness155) scaled155.toList = true :=
  Eq.refl true
private theorem marginRaw155 : marginCheck 13 (adjData adj155) scaled155.toList = true :=
  Eq.refl true
private theorem increasingRaw155 : increasing (vertices155.toList.map (vertexKey code155)) = true :=
  Eq.refl true
private theorem edgesRaw155 : ((orderedEdges code155) == edges155) = true :=
  Eq.refl true
private theorem adjRaw155 :
    ((predecessorsFrom code155 vertices155 edges155).toList == adj155.toList) = true :=
  Eq.refl true

private theorem adjChecked155 :
    (letI := codeOrder code155; indexedPredecessors code155.graph) = adj155 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code155 vertices155 increasingRaw155,
    beq_iff_eq.mp edgesRaw155]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw155)

private theorem strict155 :
    4 * codeD code155 < (Fintype.card code155.Vertex - 6) * codeC code155 :=
  MostafaFinal.strict_of_compact code155 adj155 witness155 scaled155 2
    adjChecked155.symm bfsRaw155 scoresRaw155 marginRaw155

private theorem decoded155 : decodeKey 4 [17, 289, 290, 560, 821] = some code155 := by
  have hserial : serialCode code155 = [17, 289, 290, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code155 (by decide) (by decide +kernel)

private def code156 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 1, 4].get⟩
private def adj156 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [8, 9, 12], [2, 7], [3, 6], [3, 5], [5, 10], [9, 11], [10, 12], [5, 11]]
private def witness156 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled156 : Vector Nat 13 := #v[0, 11, 21, 37, 21, 33, 3, 7, 35, 9, 1, 1, 9]
private def vertices156 : Vector code156.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code156.extra 4))⟩]
private def edges156 : List (code156.Vertex × code156.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code156.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code156.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw156 : bfsCheck 13 (adjData adj156) (witnessData witness156) = true :=
  Eq.refl true
private theorem scoresRaw156 : scoresCheck 13 1 (witnessData witness156) scaled156.toList = true :=
  Eq.refl true
private theorem marginRaw156 : marginCheck 13 (adjData adj156) scaled156.toList = true :=
  Eq.refl true
private theorem increasingRaw156 : increasing (vertices156.toList.map (vertexKey code156)) = true :=
  Eq.refl true
private theorem edgesRaw156 : ((orderedEdges code156) == edges156) = true :=
  Eq.refl true
private theorem adjRaw156 :
    ((predecessorsFrom code156 vertices156 edges156).toList == adj156.toList) = true :=
  Eq.refl true

private theorem adjChecked156 :
    (letI := codeOrder code156; indexedPredecessors code156.graph) = adj156 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code156 vertices156 increasingRaw156,
    beq_iff_eq.mp edgesRaw156]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw156)

private theorem strict156 :
    4 * codeD code156 < (Fintype.card code156.Vertex - 6) * codeC code156 :=
  MostafaFinal.strict_of_compact code156 adj156 witness156 scaled156 1
    adjChecked156.symm bfsRaw156 scoresRaw156 marginRaw156

private theorem decoded156 : decodeKey 4 [17, 289, 290, 561, 820] = some code156 := by
  have hserial : serialCode code156 = [17, 289, 290, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code156 (by decide) (by decide +kernel)

private def code157 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 2, 3].get⟩
private def adj157 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [9, 10, 12], [2, 7], [3, 6], [3, 9], [5, 8], [5, 11], [10, 12], [5, 11]]
private def witness157 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled157 : Vector Nat 13 := #v[0, 22, 42, 74, 42, 55, 6, 14, 70, 64, 10, 1, 10]
private def vertices157 : Vector code157.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code157.extra 4))⟩]
private def edges157 : List (code157.Vertex × code157.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code157.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code157.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code157.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code157.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw157 : bfsCheck 13 (adjData adj157) (witnessData witness157) = true :=
  Eq.refl true
private theorem scoresRaw157 : scoresCheck 13 2 (witnessData witness157) scaled157.toList = true :=
  Eq.refl true
private theorem marginRaw157 : marginCheck 13 (adjData adj157) scaled157.toList = true :=
  Eq.refl true
private theorem increasingRaw157 : increasing (vertices157.toList.map (vertexKey code157)) = true :=
  Eq.refl true
private theorem edgesRaw157 : ((orderedEdges code157) == edges157) = true :=
  Eq.refl true
private theorem adjRaw157 :
    ((predecessorsFrom code157 vertices157 edges157).toList == adj157.toList) = true :=
  Eq.refl true

private theorem adjChecked157 :
    (letI := codeOrder code157; indexedPredecessors code157.graph) = adj157 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code157 vertices157 increasingRaw157,
    beq_iff_eq.mp edgesRaw157]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw157)

private theorem strict157 :
    4 * codeD code157 < (Fintype.card code157.Vertex - 6) * codeC code157 :=
  MostafaFinal.strict_of_compact code157 adj157 witness157 scaled157 2
    adjChecked157.symm bfsRaw157 scoresRaw157 marginRaw157

private theorem decoded157 : decodeKey 4 [17, 289, 290, 562, 819] = some code157 := by
  have hserial : serialCode code157 = [17, 289, 290, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code157 (by decide) (by decide +kernel)

private def code158 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 0, 4].get⟩
private def adj158 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 9, 12], [2, 7], [6, 8], [3, 7], [5, 10], [9, 11], [10, 12], [5, 11]]
private def witness158 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled158 : Vector Nat 13 := #v[0, 22, 49, 76, 45, 66, 10, 11, 19, 18, 2, 2, 18]
private def vertices158 : Vector code158.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code158.extra 4))⟩]
private def edges158 : List (code158.Vertex × code158.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code158.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code158.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code158.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw158 : bfsCheck 13 (adjData adj158) (witnessData witness158) = true :=
  Eq.refl true
private theorem scoresRaw158 : scoresCheck 13 2 (witnessData witness158) scaled158.toList = true :=
  Eq.refl true
private theorem marginRaw158 : marginCheck 13 (adjData adj158) scaled158.toList = true :=
  Eq.refl true
private theorem increasingRaw158 : increasing (vertices158.toList.map (vertexKey code158)) = true :=
  Eq.refl true
private theorem edgesRaw158 : ((orderedEdges code158) == edges158) = true :=
  Eq.refl true
private theorem adjRaw158 :
    ((predecessorsFrom code158 vertices158 edges158).toList == adj158.toList) = true :=
  Eq.refl true

private theorem adjChecked158 :
    (letI := codeOrder code158; indexedPredecessors code158.graph) = adj158 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code158 vertices158 increasingRaw158,
    beq_iff_eq.mp edgesRaw158]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw158)

private theorem strict158 :
    4 * codeD code158 < (Fintype.card code158.Vertex - 6) * codeC code158 :=
  MostafaFinal.strict_of_compact code158 adj158 witness158 scaled158 2
    adjChecked158.symm bfsRaw158 scoresRaw158 marginRaw158

private theorem decoded158 : decodeKey 4 [17, 289, 291, 560, 820] = some code158 := by
  have hserial : serialCode code158 = [17, 289, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code158 (by decide) (by decide +kernel)

private def code159 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 1, 3].get⟩
private def adj159 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [9, 10, 12], [2, 7], [6, 8], [3, 7], [3, 5], [5, 11], [10, 12], [5, 11]]
private def witness159 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled159 : Vector Nat 13 := #v[0, 44, 98, 152, 90, 110, 20, 22, 38, 128, 20, 2, 20]
private def vertices159 : Vector code159.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code159.extra 4))⟩]
private def edges159 : List (code159.Vertex × code159.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code159.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code159.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code159.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code159.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code159.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw159 : bfsCheck 13 (adjData adj159) (witnessData witness159) = true :=
  Eq.refl true
private theorem scoresRaw159 : scoresCheck 13 4 (witnessData witness159) scaled159.toList = true :=
  Eq.refl true
private theorem marginRaw159 : marginCheck 13 (adjData adj159) scaled159.toList = true :=
  Eq.refl true
private theorem increasingRaw159 : increasing (vertices159.toList.map (vertexKey code159)) = true :=
  Eq.refl true
private theorem edgesRaw159 : ((orderedEdges code159) == edges159) = true :=
  Eq.refl true
private theorem adjRaw159 :
    ((predecessorsFrom code159 vertices159 edges159).toList == adj159.toList) = true :=
  Eq.refl true

private theorem adjChecked159 :
    (letI := codeOrder code159; indexedPredecessors code159.graph) = adj159 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code159 vertices159 increasingRaw159,
    beq_iff_eq.mp edgesRaw159]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw159)

private theorem strict159 :
    4 * codeD code159 < (Fintype.card code159.Vertex - 6) * codeC code159 :=
  MostafaFinal.strict_of_compact code159 adj159 witness159 scaled159 4
    adjChecked159.symm bfsRaw159 scoresRaw159 marginRaw159

private theorem decoded159 : decodeKey 4 [17, 289, 291, 561, 819] = some code159 := by
  have hserial : serialCode code159 = [17, 289, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code159 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 290, 560, 821],
  [17, 289, 290, 561, 820],
  [17, 289, 290, 562, 819],
  [17, 289, 291, 560, 820],
  [17, 289, 291, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code155, code156, code157, code158, code159] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded155, decoded156, decoded157, decoded158, decoded159]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict155
  · exact strict156
  · exact strict157
  · exact strict158
  · exact strict159

end ScoreK4From0155To0160
