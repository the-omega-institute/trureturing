/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0110To0115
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

namespace ScoreK4From0110To0115

private def code110 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 1, 5].get⟩
private def adj110 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 7], [7, 8, 12], [1, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness110 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (7, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled110 : Vector Nat 13 := #v[0, 38, 74, 74, 4, 2, 16, 72, 25, 11, 4, 11, 25]
private def vertices110 : Vector code110.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code110.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code110.extra 4))⟩]
private def edges110 : List (code110.Vertex × code110.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code110.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code110.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code110.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code110.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code110.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw110 : bfsCheck 13 (adjData adj110) (witnessData witness110) = true :=
  Eq.refl true
private theorem scoresRaw110 : scoresCheck 13 2 (witnessData witness110) scaled110.toList = true :=
  Eq.refl true
private theorem marginRaw110 : marginCheck 13 (adjData adj110) scaled110.toList = true :=
  Eq.refl true
private theorem increasingRaw110 : increasing (vertices110.toList.map (vertexKey code110)) = true :=
  Eq.refl true
private theorem edgesRaw110 : ((orderedEdges code110) == edges110) = true :=
  Eq.refl true
private theorem adjRaw110 :
    ((predecessorsFrom code110 vertices110 edges110).toList == adj110.toList) = true :=
  Eq.refl true

private theorem adjChecked110 :
    (letI := codeOrder code110; indexedPredecessors code110.graph) = adj110 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code110 vertices110 increasingRaw110,
    beq_iff_eq.mp edgesRaw110]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw110)

private theorem strict110 :
    4 * codeD code110 < (Fintype.card code110.Vertex - 6) * codeC code110 :=
  MostafaFinal.strict_of_compact code110 adj110 witness110 scaled110 2
    adjChecked110.symm bfsRaw110 scoresRaw110 marginRaw110

private theorem decoded110 : decodeKey 4 [16, 288, 291, 561, 821] = some code110 := by
  have hserial : serialCode code110 = [16, 288, 291, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code110 (by decide) (by decide +kernel)

private def code111 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 2, 4].get⟩
private def adj111 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 7], [8, 9, 12], [1, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [10, 12], [3, 11]]
private def witness111 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled111 : Vector Nat 13 := #v[0, 19, 37, 33, 2, 1, 8, 36, 35, 9, 1, 1, 9]
private def vertices111 : Vector code111.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code111.extra 4))⟩]
private def edges111 : List (code111.Vertex × code111.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code111.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code111.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code111.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw111 : bfsCheck 13 (adjData adj111) (witnessData witness111) = true :=
  Eq.refl true
private theorem scoresRaw111 : scoresCheck 13 1 (witnessData witness111) scaled111.toList = true :=
  Eq.refl true
private theorem marginRaw111 : marginCheck 13 (adjData adj111) scaled111.toList = true :=
  Eq.refl true
private theorem increasingRaw111 : increasing (vertices111.toList.map (vertexKey code111)) = true :=
  Eq.refl true
private theorem edgesRaw111 : ((orderedEdges code111) == edges111) = true :=
  Eq.refl true
private theorem adjRaw111 :
    ((predecessorsFrom code111 vertices111 edges111).toList == adj111.toList) = true :=
  Eq.refl true

private theorem adjChecked111 :
    (letI := codeOrder code111; indexedPredecessors code111.graph) = adj111 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code111 vertices111 increasingRaw111,
    beq_iff_eq.mp edgesRaw111]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw111)

private theorem strict111 :
    4 * codeD code111 < (Fintype.card code111.Vertex - 6) * codeC code111 :=
  MostafaFinal.strict_of_compact code111 adj111 witness111 scaled111 1
    adjChecked111.symm bfsRaw111 scoresRaw111 marginRaw111

private theorem decoded111 : decodeKey 4 [16, 288, 291, 562, 820] = some code111 := by
  have hserial : serialCode code111 = [16, 288, 291, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code111 (by decide) (by decide +kernel)

private def code112 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 3, 3].get⟩
private def adj112 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 7], [9, 10, 12], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [3, 8], [3, 11], [10, 12], [3, 11]]
private def witness112 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (8, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled112 : Vector Nat 13 := #v[0, 38, 74, 55, 4, 2, 16, 72, 70, 64, 10, 1, 10]
private def vertices112 : Vector code112.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩]
private def edges112 : List (code112.Vertex × code112.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code112.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code112.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw112 : bfsCheck 13 (adjData adj112) (witnessData witness112) = true :=
  Eq.refl true
private theorem scoresRaw112 : scoresCheck 13 2 (witnessData witness112) scaled112.toList = true :=
  Eq.refl true
private theorem marginRaw112 : marginCheck 13 (adjData adj112) scaled112.toList = true :=
  Eq.refl true
private theorem increasingRaw112 : increasing (vertices112.toList.map (vertexKey code112)) = true :=
  Eq.refl true
private theorem edgesRaw112 : ((orderedEdges code112) == edges112) = true :=
  Eq.refl true
private theorem adjRaw112 :
    ((predecessorsFrom code112 vertices112 edges112).toList == adj112.toList) = true :=
  Eq.refl true

private theorem adjChecked112 :
    (letI := codeOrder code112; indexedPredecessors code112.graph) = adj112 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code112 vertices112 increasingRaw112,
    beq_iff_eq.mp edgesRaw112]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw112)

private theorem strict112 :
    4 * codeD code112 < (Fintype.card code112.Vertex - 6) * codeC code112 :=
  MostafaFinal.strict_of_compact code112 adj112 witness112 scaled112 2
    adjChecked112.symm bfsRaw112 scoresRaw112 marginRaw112

private theorem decoded112 : decodeKey 4 [16, 288, 291, 563, 819] = some code112 := by
  have hserial : serialCode code112 = [16, 288, 291, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code112 (by decide) (by decide +kernel)

private def code113 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 0, 5].get⟩
private def adj113 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 8, 12], [1, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness113 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled113 : Vector Nat 13 := #v[0, 88, 158, 148, 26, 10, 20, 46, 50, 22, 8, 22, 50]
private def vertices113 : Vector code113.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code113.extra 4))⟩]
private def edges113 : List (code113.Vertex × code113.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw113 : bfsCheck 13 (adjData adj113) (witnessData witness113) = true :=
  Eq.refl true
private theorem scoresRaw113 : scoresCheck 13 4 (witnessData witness113) scaled113.toList = true :=
  Eq.refl true
private theorem marginRaw113 : marginCheck 13 (adjData adj113) scaled113.toList = true :=
  Eq.refl true
private theorem increasingRaw113 : increasing (vertices113.toList.map (vertexKey code113)) = true :=
  Eq.refl true
private theorem edgesRaw113 : ((orderedEdges code113) == edges113) = true :=
  Eq.refl true
private theorem adjRaw113 :
    ((predecessorsFrom code113 vertices113 edges113).toList == adj113.toList) = true :=
  Eq.refl true

private theorem adjChecked113 :
    (letI := codeOrder code113; indexedPredecessors code113.graph) = adj113 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code113 vertices113 increasingRaw113,
    beq_iff_eq.mp edgesRaw113]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw113)

private theorem strict113 :
    4 * codeD code113 < (Fintype.card code113.Vertex - 6) * codeC code113 :=
  MostafaFinal.strict_of_compact code113 adj113 witness113 scaled113 4
    adjChecked113.symm bfsRaw113 scoresRaw113 marginRaw113

private theorem decoded113 : decodeKey 4 [16, 288, 292, 560, 821] = some code113 := by
  have hserial : serialCode code113 = [16, 288, 292, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code113 (by decide) (by decide +kernel)

private def code114 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 1, 4].get⟩
private def adj114 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 7, 8], [8, 9, 12], [1, 5], [4, 6], [5, 7], [2, 6], [2, 3], [3, 10], [9, 11], [10, 12], [3, 11]]
private def witness114 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled114 : Vector Nat 13 := #v[0, 44, 79, 66, 13, 5, 10, 23, 70, 18, 2, 2, 18]
private def vertices114 : Vector code114.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code114.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code114.extra 4))⟩]
private def edges114 : List (code114.Vertex × code114.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code114.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code114.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw114 : bfsCheck 13 (adjData adj114) (witnessData witness114) = true :=
  Eq.refl true
private theorem scoresRaw114 : scoresCheck 13 2 (witnessData witness114) scaled114.toList = true :=
  Eq.refl true
private theorem marginRaw114 : marginCheck 13 (adjData adj114) scaled114.toList = true :=
  Eq.refl true
private theorem increasingRaw114 : increasing (vertices114.toList.map (vertexKey code114)) = true :=
  Eq.refl true
private theorem edgesRaw114 : ((orderedEdges code114) == edges114) = true :=
  Eq.refl true
private theorem adjRaw114 :
    ((predecessorsFrom code114 vertices114 edges114).toList == adj114.toList) = true :=
  Eq.refl true

private theorem adjChecked114 :
    (letI := codeOrder code114; indexedPredecessors code114.graph) = adj114 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code114 vertices114 increasingRaw114,
    beq_iff_eq.mp edgesRaw114]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw114)

private theorem strict114 :
    4 * codeD code114 < (Fintype.card code114.Vertex - 6) * codeC code114 :=
  MostafaFinal.strict_of_compact code114 adj114 witness114 scaled114 2
    adjChecked114.symm bfsRaw114 scoresRaw114 marginRaw114

private theorem decoded114 : decodeKey 4 [16, 288, 292, 561, 820] = some code114 := by
  have hserial : serialCode code114 = [16, 288, 292, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code114 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 291, 561, 821],
  [16, 288, 291, 562, 820],
  [16, 288, 291, 563, 819],
  [16, 288, 292, 560, 821],
  [16, 288, 292, 561, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code110, code111, code112, code113, code114] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded110, decoded111, decoded112, decoded113, decoded114]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict110
  · exact strict111
  · exact strict112
  · exact strict113
  · exact strict114

end ScoreK4From0110To0115
