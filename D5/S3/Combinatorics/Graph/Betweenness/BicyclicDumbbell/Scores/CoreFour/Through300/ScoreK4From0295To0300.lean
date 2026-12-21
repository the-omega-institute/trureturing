/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0295To0300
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

namespace ScoreK4From0295To0300

private def code295 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 3, 1, 3].get⟩
private def adj295 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 10], [2, 4], [10, 11, 13], [2, 8], [7, 9], [4, 8], [4, 6], [6, 12], [11, 13], [6, 12]]
private def witness295 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 2), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 2), (5, 2), (2, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled295 : Vector Nat 14 := #v[0, 48, 138, 88, 174, 116, 122, 26, 24, 38, 144, 22, 2, 22]
private def vertices295 : Vector code295.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code295.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code295.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code295.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code295.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code295.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code295.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code295.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code295.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code295.extra 4))⟩]
private def edges295 : List (code295.Vertex × code295.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code295.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code295.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code295.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code295.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code295.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code295.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code295.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code295.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code295.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code295.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code295.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code295.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code295.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code295.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code295.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code295.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code295.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code295.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code295.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw295 : bfsCheck 14 (adjData adj295) (witnessData witness295) = true :=
  Eq.refl true
private theorem scoresRaw295 : scoresCheck 14 4 (witnessData witness295) scaled295.toList = true :=
  Eq.refl true
private theorem marginRaw295 : marginCheck 14 (adjData adj295) scaled295.toList = true :=
  Eq.refl true
private theorem increasingRaw295 : increasing (vertices295.toList.map (vertexKey code295)) = true :=
  Eq.refl true
private theorem edgesRaw295 : ((orderedEdges code295) == edges295) = true :=
  Eq.refl true
private theorem adjRaw295 :
    ((predecessorsFrom code295 vertices295 edges295).toList == adj295.toList) = true :=
  Eq.refl true

private theorem adjChecked295 :
    (letI := codeOrder code295; indexedPredecessors code295.graph) = adj295 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code295 vertices295 increasingRaw295,
    beq_iff_eq.mp edgesRaw295]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw295)

private theorem strict295 :
    4 * codeD code295 < (Fintype.card code295.Vertex - 6) * codeC code295 :=
  MostafaFinal.strict_of_compact code295 adj295 witness295 scaled295 4
    adjChecked295.symm bfsRaw295 scoresRaw295 marginRaw295

private theorem decoded295 : decodeKey 4 [18, 289, 291, 561, 819] = some code295 := by
  have hserial : serialCode code295 = [18, 289, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code295 (by decide) (by decide +kernel)

private def code296 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 4, 0, 3].get⟩
private def adj296 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 10], [2, 4], [4, 11, 13], [2, 8], [7, 9], [8, 10], [4, 9], [6, 12], [11, 13], [6, 12]]
private def witness296 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled296 : Vector Nat 14 := #v[0, 24, 74, 44, 84, 58, 61, 18, 12, 14, 22, 11, 1, 11]
private def vertices296 : Vector code296.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code296.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code296.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code296.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code296.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code296.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code296.extra 4))⟩]
private def edges296 : List (code296.Vertex × code296.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code296.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code296.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code296.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code296.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code296.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code296.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code296.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code296.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code296.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code296.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code296.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code296.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code296.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code296.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code296.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code296.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw296 : bfsCheck 14 (adjData adj296) (witnessData witness296) = true :=
  Eq.refl true
private theorem scoresRaw296 : scoresCheck 14 2 (witnessData witness296) scaled296.toList = true :=
  Eq.refl true
private theorem marginRaw296 : marginCheck 14 (adjData adj296) scaled296.toList = true :=
  Eq.refl true
private theorem increasingRaw296 : increasing (vertices296.toList.map (vertexKey code296)) = true :=
  Eq.refl true
private theorem edgesRaw296 : ((orderedEdges code296) == edges296) = true :=
  Eq.refl true
private theorem adjRaw296 :
    ((predecessorsFrom code296 vertices296 edges296).toList == adj296.toList) = true :=
  Eq.refl true

private theorem adjChecked296 :
    (letI := codeOrder code296; indexedPredecessors code296.graph) = adj296 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code296 vertices296 increasingRaw296,
    beq_iff_eq.mp edgesRaw296]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw296)

private theorem strict296 :
    4 * codeD code296 < (Fintype.card code296.Vertex - 6) * codeC code296 :=
  MostafaFinal.strict_of_compact code296 adj296 witness296 scaled296 2
    adjChecked296.symm bfsRaw296 scoresRaw296 marginRaw296

private theorem decoded296 : decodeKey 4 [18, 289, 292, 560, 819] = some code296 := by
  have hserial : serialCode code296 = [18, 289, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code296 (by decide) (by decide +kernel)

private def code297 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 2, 2, 0, 4].get⟩
private def adj297 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 9], [2, 7], [4, 10, 13], [4, 5], [2, 9], [4, 8], [6, 11], [10, 12], [11, 13], [6, 12]]
private def witness297 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (4, 1), (7, 2), (5, 1), (4, 1), (5, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled297 : Vector Nat 14 := #v[0, 24, 64, 44, 84, 33, 74, 37, 33, 37, 20, 2, 2, 20]
private def vertices297 : Vector code297.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code297.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code297.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code297.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code297.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code297.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code297.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code297.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code297.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code297.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code297.extra 4))⟩]
private def edges297 : List (code297.Vertex × code297.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code297.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code297.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code297.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code297.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code297.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code297.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code297.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code297.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code297.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code297.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code297.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code297.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code297.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code297.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code297.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code297.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code297.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code297.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code297.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code297.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw297 : bfsCheck 14 (adjData adj297) (witnessData witness297) = true :=
  Eq.refl true
private theorem scoresRaw297 : scoresCheck 14 2 (witnessData witness297) scaled297.toList = true :=
  Eq.refl true
private theorem marginRaw297 : marginCheck 14 (adjData adj297) scaled297.toList = true :=
  Eq.refl true
private theorem increasingRaw297 : increasing (vertices297.toList.map (vertexKey code297)) = true :=
  Eq.refl true
private theorem edgesRaw297 : ((orderedEdges code297) == edges297) = true :=
  Eq.refl true
private theorem adjRaw297 :
    ((predecessorsFrom code297 vertices297 edges297).toList == adj297.toList) = true :=
  Eq.refl true

private theorem adjChecked297 :
    (letI := codeOrder code297; indexedPredecessors code297.graph) = adj297 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code297 vertices297 increasingRaw297,
    beq_iff_eq.mp edgesRaw297]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw297)

private theorem strict297 :
    4 * codeD code297 < (Fintype.card code297.Vertex - 6) * codeC code297 :=
  MostafaFinal.strict_of_compact code297 adj297 witness297 scaled297 2
    adjChecked297.symm bfsRaw297 scoresRaw297 marginRaw297

private theorem decoded297 : decodeKey 4 [18, 290, 290, 560, 820] = some code297 := by
  have hserial : serialCode code297 = [18, 290, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code297 (by decide) (by decide +kernel)

private def code298 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 2, 2, 1, 3].get⟩
private def adj298 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 9, 10], [2, 7], [10, 11, 13], [4, 5], [2, 9], [4, 8], [4, 6], [6, 12], [11, 13], [6, 12]]
private def witness298 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (4, 1), (8, 2), (5, 1), (4, 1), (5, 1), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (7, 4), (8, 4), (4, 2), (6, 2), (2, 2), (5, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled298 : Vector Nat 14 := #v[0, 48, 128, 88, 168, 66, 122, 74, 66, 74, 144, 22, 2, 22]
private def vertices298 : Vector code298.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code298.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code298.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code298.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code298.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code298.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code298.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code298.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code298.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code298.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code298.extra 4))⟩]
private def edges298 : List (code298.Vertex × code298.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code298.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code298.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code298.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code298.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code298.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code298.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code298.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code298.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code298.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code298.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code298.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code298.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code298.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code298.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code298.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code298.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code298.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code298.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code298.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code298.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw298 : bfsCheck 14 (adjData adj298) (witnessData witness298) = true :=
  Eq.refl true
private theorem scoresRaw298 : scoresCheck 14 4 (witnessData witness298) scaled298.toList = true :=
  Eq.refl true
private theorem marginRaw298 : marginCheck 14 (adjData adj298) scaled298.toList = true :=
  Eq.refl true
private theorem increasingRaw298 : increasing (vertices298.toList.map (vertexKey code298)) = true :=
  Eq.refl true
private theorem edgesRaw298 : ((orderedEdges code298) == edges298) = true :=
  Eq.refl true
private theorem adjRaw298 :
    ((predecessorsFrom code298 vertices298 edges298).toList == adj298.toList) = true :=
  Eq.refl true

private theorem adjChecked298 :
    (letI := codeOrder code298; indexedPredecessors code298.graph) = adj298 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code298 vertices298 increasingRaw298,
    beq_iff_eq.mp edgesRaw298]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw298)

private theorem strict298 :
    4 * codeD code298 < (Fintype.card code298.Vertex - 6) * codeC code298 :=
  MostafaFinal.strict_of_compact code298 adj298 witness298 scaled298 4
    adjChecked298.symm bfsRaw298 scoresRaw298 marginRaw298

private theorem decoded298 : decodeKey 4 [18, 290, 290, 561, 819] = some code298 := by
  have hserial : serialCode code298 = [18, 290, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code298 (by decide) (by decide +kernel)

private def code299 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 2, 3, 0, 3].get⟩
private def adj299 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 10], [2, 7], [4, 11, 13], [4, 5], [2, 9], [8, 10], [4, 9], [6, 12], [11, 13], [6, 12]]
private def witness299 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 1), (5, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 2), (5, 2), (2, 2), (4, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled299 : Vector Nat 14 := #v[0, 24, 66, 44, 78, 50, 61, 52, 18, 20, 22, 11, 1, 11]
private def vertices299 : Vector code299.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code299.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code299.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code299.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code299.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code299.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code299.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code299.extra 4))⟩]
private def edges299 : List (code299.Vertex × code299.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code299.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code299.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code299.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code299.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code299.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code299.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code299.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code299.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code299.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code299.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code299.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code299.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code299.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code299.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code299.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code299.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code299.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw299 : bfsCheck 14 (adjData adj299) (witnessData witness299) = true :=
  Eq.refl true
private theorem scoresRaw299 : scoresCheck 14 2 (witnessData witness299) scaled299.toList = true :=
  Eq.refl true
private theorem marginRaw299 : marginCheck 14 (adjData adj299) scaled299.toList = true :=
  Eq.refl true
private theorem increasingRaw299 : increasing (vertices299.toList.map (vertexKey code299)) = true :=
  Eq.refl true
private theorem edgesRaw299 : ((orderedEdges code299) == edges299) = true :=
  Eq.refl true
private theorem adjRaw299 :
    ((predecessorsFrom code299 vertices299 edges299).toList == adj299.toList) = true :=
  Eq.refl true

private theorem adjChecked299 :
    (letI := codeOrder code299; indexedPredecessors code299.graph) = adj299 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code299 vertices299 increasingRaw299,
    beq_iff_eq.mp edgesRaw299]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw299)

private theorem strict299 :
    4 * codeD code299 < (Fintype.card code299.Vertex - 6) * codeC code299 :=
  MostafaFinal.strict_of_compact code299 adj299 witness299 scaled299 2
    adjChecked299.symm bfsRaw299 scoresRaw299 marginRaw299

private theorem decoded299 : decodeKey 4 [18, 290, 291, 560, 819] = some code299 := by
  have hserial : serialCode code299 = [18, 290, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code299 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 289, 291, 561, 819],
  [18, 289, 292, 560, 819],
  [18, 290, 290, 560, 820],
  [18, 290, 290, 561, 819],
  [18, 290, 291, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code295, code296, code297, code298, code299] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded295, decoded296, decoded297, decoded298, decoded299]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict295
  · exact strict296
  · exact strict297
  · exact strict298
  · exact strict299

end ScoreK4From0295To0300
