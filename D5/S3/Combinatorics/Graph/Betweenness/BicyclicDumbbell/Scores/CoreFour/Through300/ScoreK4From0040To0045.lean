/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0040To0045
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

namespace ScoreK4From0040To0045

private def code40 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 0, 4].get⟩
private def adj40 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 6], [4, 7, 10], [2, 4], [5, 8], [7, 9], [8, 10], [5, 9]]
private def witness40 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled40 : Vector Nat 11 := #v[0, 9, 21, 16, 25, 25, 0, 7, 1, 1, 7]
private def vertices40 : Vector code40.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code40.extra 4))⟩]
private def edges40 : List (code40.Vertex × code40.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code40.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code40.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code40.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code40.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code40.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw40 : bfsCheck 11 (adjData adj40) (witnessData witness40) = true :=
  Eq.refl true
private theorem scoresRaw40 : scoresCheck 11 1 (witnessData witness40) scaled40.toList = true :=
  Eq.refl true
private theorem marginRaw40 : marginCheck 11 (adjData adj40) scaled40.toList = true :=
  Eq.refl true
private theorem increasingRaw40 : increasing (vertices40.toList.map (vertexKey code40)) = true :=
  Eq.refl true
private theorem edgesRaw40 : ((orderedEdges code40) == edges40) = true :=
  Eq.refl true
private theorem adjRaw40 :
    ((predecessorsFrom code40 vertices40 edges40).toList == adj40.toList) = true :=
  Eq.refl true

private theorem adjChecked40 :
    (letI := codeOrder code40; indexedPredecessors code40.graph) = adj40 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code40 vertices40 increasingRaw40,
    beq_iff_eq.mp edgesRaw40]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw40)

private theorem strict40 :
    4 * codeD code40 < (Fintype.card code40.Vertex - 6) * codeC code40 :=
  MostafaFinal.strict_of_compact code40 adj40 witness40 scaled40 1
    adjChecked40.symm bfsRaw40 scoresRaw40 marginRaw40

private theorem decoded40 : decodeKey 4 [18, 288, 289, 560, 820] = some code40 := by
  have hserial : serialCode code40 = [18, 288, 289, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code40 (by decide) (by decide +kernel)

private def code41 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 1, 3].get⟩
private def adj41 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 6, 7], [7, 8, 10], [2, 4], [4, 5], [5, 9], [8, 10], [5, 9]]
private def witness41 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled41 : Vector Nat 11 := #v[0, 18, 42, 32, 50, 43, 0, 48, 8, 1, 8]
private def vertices41 : Vector code41.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code41.extra 4))⟩]
private def edges41 : List (code41.Vertex × code41.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code41.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code41.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code41.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw41 : bfsCheck 11 (adjData adj41) (witnessData witness41) = true :=
  Eq.refl true
private theorem scoresRaw41 : scoresCheck 11 2 (witnessData witness41) scaled41.toList = true :=
  Eq.refl true
private theorem marginRaw41 : marginCheck 11 (adjData adj41) scaled41.toList = true :=
  Eq.refl true
private theorem increasingRaw41 : increasing (vertices41.toList.map (vertexKey code41)) = true :=
  Eq.refl true
private theorem edgesRaw41 : ((orderedEdges code41) == edges41) = true :=
  Eq.refl true
private theorem adjRaw41 :
    ((predecessorsFrom code41 vertices41 edges41).toList == adj41.toList) = true :=
  Eq.refl true

private theorem adjChecked41 :
    (letI := codeOrder code41; indexedPredecessors code41.graph) = adj41 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code41 vertices41 increasingRaw41,
    beq_iff_eq.mp edgesRaw41]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw41)

private theorem strict41 :
    4 * codeD code41 < (Fintype.card code41.Vertex - 6) * codeC code41 :=
  MostafaFinal.strict_of_compact code41 adj41 witness41 scaled41 2
    adjChecked41.symm bfsRaw41 scoresRaw41 marginRaw41

private theorem decoded41 : decodeKey 4 [18, 288, 289, 561, 819] = some code41 := by
  have hserial : serialCode code41 = [18, 288, 289, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code41 (by decide) (by decide +kernel)

private def code42 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 0, 3].get⟩
private def adj42 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 8, 10], [2, 7], [4, 6], [5, 9], [8, 10], [5, 9]]
private def witness42 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (5, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled42 : Vector Nat 11 := #v[0, 36, 94, 64, 104, 86, 8, 10, 16, 2, 16]
private def vertices42 : Vector code42.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code42.extra 4))⟩]
private def edges42 : List (code42.Vertex × code42.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code42.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code42.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code42.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code42.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw42 : bfsCheck 11 (adjData adj42) (witnessData witness42) = true :=
  Eq.refl true
private theorem scoresRaw42 : scoresCheck 11 4 (witnessData witness42) scaled42.toList = true :=
  Eq.refl true
private theorem marginRaw42 : marginCheck 11 (adjData adj42) scaled42.toList = true :=
  Eq.refl true
private theorem increasingRaw42 : increasing (vertices42.toList.map (vertexKey code42)) = true :=
  Eq.refl true
private theorem edgesRaw42 : ((orderedEdges code42) == edges42) = true :=
  Eq.refl true
private theorem adjRaw42 :
    ((predecessorsFrom code42 vertices42 edges42).toList == adj42.toList) = true :=
  Eq.refl true

private theorem adjChecked42 :
    (letI := codeOrder code42; indexedPredecessors code42.graph) = adj42 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code42 vertices42 increasingRaw42,
    beq_iff_eq.mp edgesRaw42]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw42)

private theorem strict42 :
    4 * codeD code42 < (Fintype.card code42.Vertex - 6) * codeC code42 :=
  MostafaFinal.strict_of_compact code42 adj42 witness42 scaled42 4
    adjChecked42.symm bfsRaw42 scoresRaw42 marginRaw42

private theorem decoded42 : decodeKey 4 [18, 288, 290, 560, 819] = some code42 := by
  have hserial : serialCode code42 = [18, 288, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code42 (by decide) (by decide +kernel)

private def code43 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 0, 3].get⟩
private def adj43 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 7], [2, 4], [4, 8, 10], [2, 4], [6, 9], [8, 10], [6, 9]]
private def witness43 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (5, 4), (6, 4), (3, 2), (4, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled43 : Vector Nat 11 := #v[0, 36, 86, 64, 98, 40, 86, 40, 16, 2, 16]
private def vertices43 : Vector code43.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code43.extra 4))⟩]
private def edges43 : List (code43.Vertex × code43.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code43.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code43.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code43.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code43.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw43 : bfsCheck 11 (adjData adj43) (witnessData witness43) = true :=
  Eq.refl true
private theorem scoresRaw43 : scoresCheck 11 4 (witnessData witness43) scaled43.toList = true :=
  Eq.refl true
private theorem marginRaw43 : marginCheck 11 (adjData adj43) scaled43.toList = true :=
  Eq.refl true
private theorem increasingRaw43 : increasing (vertices43.toList.map (vertexKey code43)) = true :=
  Eq.refl true
private theorem edgesRaw43 : ((orderedEdges code43) == edges43) = true :=
  Eq.refl true
private theorem adjRaw43 :
    ((predecessorsFrom code43 vertices43 edges43).toList == adj43.toList) = true :=
  Eq.refl true

private theorem adjChecked43 :
    (letI := codeOrder code43; indexedPredecessors code43.graph) = adj43 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code43 vertices43 increasingRaw43,
    beq_iff_eq.mp edgesRaw43]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw43)

private theorem strict43 :
    4 * codeD code43 < (Fintype.card code43.Vertex - 6) * codeC code43 :=
  MostafaFinal.strict_of_compact code43 adj43 witness43 scaled43 4
    adjChecked43.symm bfsRaw43 scoresRaw43 marginRaw43

private theorem decoded43 : decodeKey 4 [18, 289, 289, 560, 819] = some code43 := by
  have hserial : serialCode code43 = [18, 289, 289, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code43 (by decide) (by decide +kernel)

private def code44 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 1, 0, 3].get⟩
private def adj44 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 7], [4, 8, 10], [2, 3], [2, 4], [5, 9], [8, 10], [5, 9]]
private def witness44 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled44 : Vector Nat 11 := #v[0, 18, 48, 32, 48, 43, 42, 0, 8, 1, 8]
private def vertices44 : Vector code44.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code44.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code44.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code44.extra 4))⟩]
private def edges44 : List (code44.Vertex × code44.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code44.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code44.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code44.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code44.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code44.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code44.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code44.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code44.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw44 : bfsCheck 11 (adjData adj44) (witnessData witness44) = true :=
  Eq.refl true
private theorem scoresRaw44 : scoresCheck 11 2 (witnessData witness44) scaled44.toList = true :=
  Eq.refl true
private theorem marginRaw44 : marginCheck 11 (adjData adj44) scaled44.toList = true :=
  Eq.refl true
private theorem increasingRaw44 : increasing (vertices44.toList.map (vertexKey code44)) = true :=
  Eq.refl true
private theorem edgesRaw44 : ((orderedEdges code44) == edges44) = true :=
  Eq.refl true
private theorem adjRaw44 :
    ((predecessorsFrom code44 vertices44 edges44).toList == adj44.toList) = true :=
  Eq.refl true

private theorem adjChecked44 :
    (letI := codeOrder code44; indexedPredecessors code44.graph) = adj44 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code44 vertices44 increasingRaw44,
    beq_iff_eq.mp edgesRaw44]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw44)

private theorem strict44 :
    4 * codeD code44 < (Fintype.card code44.Vertex - 6) * codeC code44 :=
  MostafaFinal.strict_of_compact code44 adj44 witness44 scaled44 2
    adjChecked44.symm bfsRaw44 scoresRaw44 marginRaw44

private theorem decoded44 : decodeKey 4 [19, 288, 289, 560, 819] = some code44 := by
  have hserial : serialCode code44 = [19, 288, 289, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code44 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 288, 289, 560, 820],
  [18, 288, 289, 561, 819],
  [18, 288, 290, 560, 819],
  [18, 289, 289, 560, 819],
  [19, 288, 289, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code40, code41, code42, code43, code44] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded40, decoded41, decoded42, decoded43, decoded44]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict40
  · exact strict41
  · exact strict42
  · exact strict43
  · exact strict44

end ScoreK4From0040To0045
