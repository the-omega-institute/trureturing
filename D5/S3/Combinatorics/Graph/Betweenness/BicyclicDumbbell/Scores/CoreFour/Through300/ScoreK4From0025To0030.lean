/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0025To0030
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

namespace ScoreK4From0025To0030

private def code25 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 4].get⟩
private def adj25 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 10], [1, 2], [2, 4], [4, 8], [7, 9], [8, 10], [4, 9]]
private def witness25 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled25 : Vector Nat 11 := #v[0, 19, 49, 14, 50, 14, 50, 14, 2, 2, 14]
private def vertices25 : Vector code25.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code25.extra 4))⟩]
private def edges25 : List (code25.Vertex × code25.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw25 : bfsCheck 11 (adjData adj25) (witnessData witness25) = true :=
  Eq.refl true
private theorem scoresRaw25 : scoresCheck 11 2 (witnessData witness25) scaled25.toList = true :=
  Eq.refl true
private theorem marginRaw25 : marginCheck 11 (adjData adj25) scaled25.toList = true :=
  Eq.refl true
private theorem increasingRaw25 : increasing (vertices25.toList.map (vertexKey code25)) = true :=
  Eq.refl true
private theorem edgesRaw25 : ((orderedEdges code25) == edges25) = true :=
  Eq.refl true
private theorem adjRaw25 :
    ((predecessorsFrom code25 vertices25 edges25).toList == adj25.toList) = true :=
  Eq.refl true

private theorem adjChecked25 :
    (letI := codeOrder code25; indexedPredecessors code25.graph) = adj25 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code25 vertices25 increasingRaw25,
    beq_iff_eq.mp edgesRaw25]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw25)

private theorem strict25 :
    4 * codeD code25 < (Fintype.card code25.Vertex - 6) * codeC code25 :=
  MostafaFinal.strict_of_compact code25 adj25 witness25 scaled25 2
    adjChecked25.symm bfsRaw25 scoresRaw25 marginRaw25

private theorem decoded25 : decodeKey 4 [16, 289, 289, 561, 820] = some code25 := by
  have hserial : serialCode code25 = [16, 289, 289, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code25 (by decide) (by decide +kernel)

private def code26 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 2, 3].get⟩
private def adj26 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [7, 8, 10], [1, 2], [2, 7], [4, 6], [4, 9], [8, 10], [4, 9]]
private def witness26 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (5, 2), (6, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled26 : Vector Nat 11 := #v[0, 38, 98, 28, 86, 28, 100, 96, 16, 2, 16]
private def vertices26 : Vector code26.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code26.extra 4))⟩]
private def edges26 : List (code26.Vertex × code26.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code26.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code26.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code26.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw26 : bfsCheck 11 (adjData adj26) (witnessData witness26) = true :=
  Eq.refl true
private theorem scoresRaw26 : scoresCheck 11 4 (witnessData witness26) scaled26.toList = true :=
  Eq.refl true
private theorem marginRaw26 : marginCheck 11 (adjData adj26) scaled26.toList = true :=
  Eq.refl true
private theorem increasingRaw26 : increasing (vertices26.toList.map (vertexKey code26)) = true :=
  Eq.refl true
private theorem edgesRaw26 : ((orderedEdges code26) == edges26) = true :=
  Eq.refl true
private theorem adjRaw26 :
    ((predecessorsFrom code26 vertices26 edges26).toList == adj26.toList) = true :=
  Eq.refl true

private theorem adjChecked26 :
    (letI := codeOrder code26; indexedPredecessors code26.graph) = adj26 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code26 vertices26 increasingRaw26,
    beq_iff_eq.mp edgesRaw26]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw26)

private theorem strict26 :
    4 * codeD code26 < (Fintype.card code26.Vertex - 6) * codeC code26 :=
  MostafaFinal.strict_of_compact code26 adj26 witness26 scaled26 4
    adjChecked26.symm bfsRaw26 scoresRaw26 marginRaw26

private theorem decoded26 : decodeKey 4 [16, 289, 289, 562, 819] = some code26 := by
  have hserial : serialCode code26 = [16, 289, 289, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code26 (by decide) (by decide +kernel)

private def code27 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 4].get⟩
private def adj27 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 10], [1, 6], [2, 5], [4, 8], [7, 9], [8, 10], [4, 9]]
private def witness27 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled27 : Vector Nat 11 := #v[0, 10, 26, 12, 25, 2, 6, 7, 1, 1, 7]
private def vertices27 : Vector code27.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code27.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code27.extra 4))⟩]
private def edges27 : List (code27.Vertex × code27.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code27.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code27.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code27.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw27 : bfsCheck 11 (adjData adj27) (witnessData witness27) = true :=
  Eq.refl true
private theorem scoresRaw27 : scoresCheck 11 1 (witnessData witness27) scaled27.toList = true :=
  Eq.refl true
private theorem marginRaw27 : marginCheck 11 (adjData adj27) scaled27.toList = true :=
  Eq.refl true
private theorem increasingRaw27 : increasing (vertices27.toList.map (vertexKey code27)) = true :=
  Eq.refl true
private theorem edgesRaw27 : ((orderedEdges code27) == edges27) = true :=
  Eq.refl true
private theorem adjRaw27 :
    ((predecessorsFrom code27 vertices27 edges27).toList == adj27.toList) = true :=
  Eq.refl true

private theorem adjChecked27 :
    (letI := codeOrder code27; indexedPredecessors code27.graph) = adj27 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code27 vertices27 increasingRaw27,
    beq_iff_eq.mp edgesRaw27]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw27)

private theorem strict27 :
    4 * codeD code27 < (Fintype.card code27.Vertex - 6) * codeC code27 :=
  MostafaFinal.strict_of_compact code27 adj27 witness27 scaled27 1
    adjChecked27.symm bfsRaw27 scoresRaw27 marginRaw27

private theorem decoded27 : decodeKey 4 [16, 289, 290, 560, 820] = some code27 := by
  have hserial : serialCode code27 = [16, 289, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code27 (by decide) (by decide +kernel)

private def code28 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 1, 3].get⟩
private def adj28 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [7, 8, 10], [1, 6], [2, 5], [2, 4], [4, 9], [8, 10], [4, 9]]
private def witness28 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled28 : Vector Nat 11 := #v[0, 20, 52, 24, 43, 4, 12, 48, 8, 1, 8]
private def vertices28 : Vector code28.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code28.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code28.extra 4))⟩]
private def edges28 : List (code28.Vertex × code28.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code28.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code28.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code28.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code28.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw28 : bfsCheck 11 (adjData adj28) (witnessData witness28) = true :=
  Eq.refl true
private theorem scoresRaw28 : scoresCheck 11 2 (witnessData witness28) scaled28.toList = true :=
  Eq.refl true
private theorem marginRaw28 : marginCheck 11 (adjData adj28) scaled28.toList = true :=
  Eq.refl true
private theorem increasingRaw28 : increasing (vertices28.toList.map (vertexKey code28)) = true :=
  Eq.refl true
private theorem edgesRaw28 : ((orderedEdges code28) == edges28) = true :=
  Eq.refl true
private theorem adjRaw28 :
    ((predecessorsFrom code28 vertices28 edges28).toList == adj28.toList) = true :=
  Eq.refl true

private theorem adjChecked28 :
    (letI := codeOrder code28; indexedPredecessors code28.graph) = adj28 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code28 vertices28 increasingRaw28,
    beq_iff_eq.mp edgesRaw28]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw28)

private theorem strict28 :
    4 * codeD code28 < (Fintype.card code28.Vertex - 6) * codeC code28 :=
  MostafaFinal.strict_of_compact code28 adj28 witness28 scaled28 2
    adjChecked28.symm bfsRaw28 scoresRaw28 marginRaw28

private theorem decoded28 : decodeKey 4 [16, 289, 290, 561, 819] = some code28 := by
  have hserial : serialCode code28 = [16, 289, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code28 (by decide) (by decide +kernel)

private def code29 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 0, 3].get⟩
private def adj29 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 8, 10], [1, 6], [5, 7], [2, 6], [4, 9], [8, 10], [4, 9]]
private def witness29 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled29 : Vector Nat 11 := #v[0, 52, 106, 54, 86, 14, 18, 32, 16, 2, 16]
private def vertices29 : Vector code29.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code29.extra 4))⟩]
private def edges29 : List (code29.Vertex × code29.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code29.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code29.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw29 : bfsCheck 11 (adjData adj29) (witnessData witness29) = true :=
  Eq.refl true
private theorem scoresRaw29 : scoresCheck 11 4 (witnessData witness29) scaled29.toList = true :=
  Eq.refl true
private theorem marginRaw29 : marginCheck 11 (adjData adj29) scaled29.toList = true :=
  Eq.refl true
private theorem increasingRaw29 : increasing (vertices29.toList.map (vertexKey code29)) = true :=
  Eq.refl true
private theorem edgesRaw29 : ((orderedEdges code29) == edges29) = true :=
  Eq.refl true
private theorem adjRaw29 :
    ((predecessorsFrom code29 vertices29 edges29).toList == adj29.toList) = true :=
  Eq.refl true

private theorem adjChecked29 :
    (letI := codeOrder code29; indexedPredecessors code29.graph) = adj29 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code29 vertices29 increasingRaw29,
    beq_iff_eq.mp edgesRaw29]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw29)

private theorem strict29 :
    4 * codeD code29 < (Fintype.card code29.Vertex - 6) * codeC code29 :=
  MostafaFinal.strict_of_compact code29 adj29 witness29 scaled29 4
    adjChecked29.symm bfsRaw29 scoresRaw29 marginRaw29

private theorem decoded29 : decodeKey 4 [16, 289, 291, 560, 819] = some code29 := by
  have hserial : serialCode code29 = [16, 289, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code29 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 289, 561, 820],
  [16, 289, 289, 562, 819],
  [16, 289, 290, 560, 820],
  [16, 289, 290, 561, 819],
  [16, 289, 291, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code25, code26, code27, code28, code29] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded25, decoded26, decoded27, decoded28, decoded29]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict25
  · exact strict26
  · exact strict27
  · exact strict28
  · exact strict29

end ScoreK4From0025To0030
