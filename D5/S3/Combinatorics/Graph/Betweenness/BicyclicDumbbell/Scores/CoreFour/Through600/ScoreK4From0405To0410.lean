/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0405To0410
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

namespace ScoreK4From0405To0410

private def code405 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 0, 7].get⟩
private def adj405 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 8, 14], [2, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness405 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (4, 2), (7, 2), (7, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled405 : Vector Nat 15 := #v[0, 26, 66, 102, 107, 6, 2, 18, 44, 30, 16, 9, 16, 30, 44]
private def vertices405 : Vector code405.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code405.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code405.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code405.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code405.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code405.extra 4))⟩]
private def edges405 : List (code405.Vertex × code405.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code405.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code405.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code405.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code405.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code405.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code405.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code405.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code405.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code405.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code405.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code405.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code405.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code405.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code405.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code405.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code405.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw405 : bfsCheck 15 (adjData adj405) (witnessData witness405) = true :=
  Eq.refl true
private theorem scoresRaw405 : scoresCheck 15 2 (witnessData witness405) scaled405.toList = true :=
  Eq.refl true
private theorem marginRaw405 : marginCheck 15 (adjData adj405) scaled405.toList = true :=
  Eq.refl true
private theorem increasingRaw405 : increasing (vertices405.toList.map (vertexKey code405)) = true :=
  Eq.refl true
private theorem edgesRaw405 : ((orderedEdges code405) == edges405) = true :=
  Eq.refl true
private theorem adjRaw405 :
    ((predecessorsFrom code405 vertices405 edges405).toList == adj405.toList) = true :=
  Eq.refl true

private theorem adjChecked405 :
    (letI := codeOrder code405; indexedPredecessors code405.graph) = adj405 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code405 vertices405 increasingRaw405,
    beq_iff_eq.mp edgesRaw405]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw405)

private theorem strict405 :
    4 * codeD code405 < (Fintype.card code405.Vertex - 6) * codeC code405 :=
  MostafaFinal.strict_of_compact code405 adj405 witness405 scaled405 2
    adjChecked405.symm bfsRaw405 scoresRaw405 marginRaw405

private theorem decoded405 : decodeKey 4 [17, 288, 291, 560, 823] = some code405 := by
  have hserial : serialCode code405 = [17, 288, 291, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code405 (by decide) (by decide +kernel)

private def code406 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 1, 6].get⟩
private def adj406 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [8, 9, 14], [2, 6], [5, 7], [3, 6], [3, 4], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness406 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (3, 1), (7, 1), (7, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (3, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled406 : Vector Nat 15 := #v[0, 13, 33, 51, 51, 3, 1, 9, 49, 19, 11, 3, 3, 11, 19]
private def vertices406 : Vector code406.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code406.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code406.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code406.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code406.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code406.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code406.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code406.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code406.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code406.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code406.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code406.extra 4))⟩]
private def edges406 : List (code406.Vertex × code406.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code406.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code406.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code406.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code406.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code406.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code406.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code406.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code406.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code406.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code406.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code406.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code406.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code406.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code406.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code406.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code406.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code406.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code406.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code406.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code406.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code406.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code406.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw406 : bfsCheck 15 (adjData adj406) (witnessData witness406) = true :=
  Eq.refl true
private theorem scoresRaw406 : scoresCheck 15 1 (witnessData witness406) scaled406.toList = true :=
  Eq.refl true
private theorem marginRaw406 : marginCheck 15 (adjData adj406) scaled406.toList = true :=
  Eq.refl true
private theorem increasingRaw406 : increasing (vertices406.toList.map (vertexKey code406)) = true :=
  Eq.refl true
private theorem edgesRaw406 : ((orderedEdges code406) == edges406) = true :=
  Eq.refl true
private theorem adjRaw406 :
    ((predecessorsFrom code406 vertices406 edges406).toList == adj406.toList) = true :=
  Eq.refl true

private theorem adjChecked406 :
    (letI := codeOrder code406; indexedPredecessors code406.graph) = adj406 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code406 vertices406 increasingRaw406,
    beq_iff_eq.mp edgesRaw406]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw406)

private theorem strict406 :
    4 * codeD code406 < (Fintype.card code406.Vertex - 6) * codeC code406 :=
  MostafaFinal.strict_of_compact code406 adj406 witness406 scaled406 1
    adjChecked406.symm bfsRaw406 scoresRaw406 marginRaw406

private theorem decoded406 : decodeKey 4 [17, 288, 291, 561, 822] = some code406 := by
  have hserial : serialCode code406 = [17, 288, 291, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code406 (by decide) (by decide +kernel)

private def code407 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 2, 5].get⟩
private def adj407 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [9, 10, 14], [2, 6], [5, 7], [3, 6], [3, 9], [4, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness407 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (7, 2), (6, 2), (3, 2), (8, 2), (8, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled407 : Vector Nat 15 := #v[0, 26, 66, 102, 94, 6, 2, 18, 98, 96, 31, 13, 4, 13, 31]
private def vertices407 : Vector code407.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code407.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code407.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code407.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code407.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code407.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code407.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code407.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code407.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code407.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code407.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code407.extra 4))⟩]
private def edges407 : List (code407.Vertex × code407.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code407.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code407.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code407.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code407.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code407.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code407.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code407.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code407.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code407.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code407.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code407.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code407.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code407.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code407.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code407.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code407.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code407.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code407.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code407.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code407.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code407.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code407.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw407 : bfsCheck 15 (adjData adj407) (witnessData witness407) = true :=
  Eq.refl true
private theorem scoresRaw407 : scoresCheck 15 2 (witnessData witness407) scaled407.toList = true :=
  Eq.refl true
private theorem marginRaw407 : marginCheck 15 (adjData adj407) scaled407.toList = true :=
  Eq.refl true
private theorem increasingRaw407 : increasing (vertices407.toList.map (vertexKey code407)) = true :=
  Eq.refl true
private theorem edgesRaw407 : ((orderedEdges code407) == edges407) = true :=
  Eq.refl true
private theorem adjRaw407 :
    ((predecessorsFrom code407 vertices407 edges407).toList == adj407.toList) = true :=
  Eq.refl true

private theorem adjChecked407 :
    (letI := codeOrder code407; indexedPredecessors code407.graph) = adj407 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code407 vertices407 increasingRaw407,
    beq_iff_eq.mp edgesRaw407]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw407)

private theorem strict407 :
    4 * codeD code407 < (Fintype.card code407.Vertex - 6) * codeC code407 :=
  MostafaFinal.strict_of_compact code407 adj407 witness407 scaled407 2
    adjChecked407.symm bfsRaw407 scoresRaw407 marginRaw407

private theorem decoded407 : decodeKey 4 [17, 288, 291, 562, 821] = some code407 := by
  have hserial : serialCode code407 = [17, 288, 291, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code407 (by decide) (by decide +kernel)

private def code408 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 3, 4].get⟩
private def adj408 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [10, 11, 14], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [4, 9], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness408 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (2, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (2, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled408 : Vector Nat 15 := #v[0, 13, 33, 51, 41, 3, 1, 9, 49, 48, 45, 11, 1, 1, 11]
private def vertices408 : Vector code408.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code408.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code408.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code408.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code408.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code408.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code408.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code408.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code408.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code408.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code408.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code408.extra 4))⟩]
private def edges408 : List (code408.Vertex × code408.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code408.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code408.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code408.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code408.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code408.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code408.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code408.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code408.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code408.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code408.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code408.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code408.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code408.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code408.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code408.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code408.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code408.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code408.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code408.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code408.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code408.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code408.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw408 : bfsCheck 15 (adjData adj408) (witnessData witness408) = true :=
  Eq.refl true
private theorem scoresRaw408 : scoresCheck 15 1 (witnessData witness408) scaled408.toList = true :=
  Eq.refl true
private theorem marginRaw408 : marginCheck 15 (adjData adj408) scaled408.toList = true :=
  Eq.refl true
private theorem increasingRaw408 : increasing (vertices408.toList.map (vertexKey code408)) = true :=
  Eq.refl true
private theorem edgesRaw408 : ((orderedEdges code408) == edges408) = true :=
  Eq.refl true
private theorem adjRaw408 :
    ((predecessorsFrom code408 vertices408 edges408).toList == adj408.toList) = true :=
  Eq.refl true

private theorem adjChecked408 :
    (letI := codeOrder code408; indexedPredecessors code408.graph) = adj408 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code408 vertices408 increasingRaw408,
    beq_iff_eq.mp edgesRaw408]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw408)

private theorem strict408 :
    4 * codeD code408 < (Fintype.card code408.Vertex - 6) * codeC code408 :=
  MostafaFinal.strict_of_compact code408 adj408 witness408 scaled408 1
    adjChecked408.symm bfsRaw408 scoresRaw408 marginRaw408

private theorem decoded408 : decodeKey 4 [17, 288, 291, 563, 820] = some code408 := by
  have hserial : serialCode code408 = [17, 288, 291, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code408 (by decide) (by decide +kernel)

private def code409 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 4, 3].get⟩
private def adj409 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [11, 12, 14], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [9, 11], [4, 10], [4, 13], [12, 14], [4, 13]]
private def witness409 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (8, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (0, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (7, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (7, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (6, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (1, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (8, 2), (7, 2), (2, 2), (9, 2), (9, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (1, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled409 : Vector Nat 15 := #v[0, 26, 66, 102, 67, 6, 2, 18, 98, 96, 90, 80, 12, 1, 12]
private def vertices409 : Vector code409.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code409.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code409.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code409.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code409.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code409.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code409.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code409.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code409.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code409.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code409.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code409.extra 4))⟩]
private def edges409 : List (code409.Vertex × code409.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code409.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code409.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code409.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code409.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code409.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code409.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code409.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code409.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code409.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code409.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code409.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code409.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code409.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code409.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code409.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code409.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code409.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code409.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code409.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code409.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code409.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code409.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw409 : bfsCheck 15 (adjData adj409) (witnessData witness409) = true :=
  Eq.refl true
private theorem scoresRaw409 : scoresCheck 15 2 (witnessData witness409) scaled409.toList = true :=
  Eq.refl true
private theorem marginRaw409 : marginCheck 15 (adjData adj409) scaled409.toList = true :=
  Eq.refl true
private theorem increasingRaw409 : increasing (vertices409.toList.map (vertexKey code409)) = true :=
  Eq.refl true
private theorem edgesRaw409 : ((orderedEdges code409) == edges409) = true :=
  Eq.refl true
private theorem adjRaw409 :
    ((predecessorsFrom code409 vertices409 edges409).toList == adj409.toList) = true :=
  Eq.refl true

private theorem adjChecked409 :
    (letI := codeOrder code409; indexedPredecessors code409.graph) = adj409 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code409 vertices409 increasingRaw409,
    beq_iff_eq.mp edgesRaw409]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw409)

private theorem strict409 :
    4 * codeD code409 < (Fintype.card code409.Vertex - 6) * codeC code409 :=
  MostafaFinal.strict_of_compact code409 adj409 witness409 scaled409 2
    adjChecked409.symm bfsRaw409 scoresRaw409 marginRaw409

private theorem decoded409 : decodeKey 4 [17, 288, 291, 564, 819] = some code409 := by
  have hserial : serialCode code409 = [17, 288, 291, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code409 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 291, 560, 823],
  [17, 288, 291, 561, 822],
  [17, 288, 291, 562, 821],
  [17, 288, 291, 563, 820],
  [17, 288, 291, 564, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code405, code406, code407, code408, code409] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded405, decoded406, decoded407, decoded408, decoded409]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict405
  · exact strict406
  · exact strict407
  · exact strict408
  · exact strict409

end ScoreK4From0405To0410
