/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0130To0135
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

namespace ScoreK4From0130To0135

private def code130 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 2, 3].get⟩
private def adj130 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [9, 10, 12], [1, 6], [5, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [4, 11]]
private def witness130 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (6, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (8, 4), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled130 : Vector Nat 13 := #v[0, 64, 154, 74, 110, 14, 22, 44, 140, 128, 20, 2, 20]
private def vertices130 : Vector code130.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code130.extra 4))⟩]
private def edges130 : List (code130.Vertex × code130.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code130.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code130.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code130.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code130.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code130.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw130 : bfsCheck 13 (adjData adj130) (witnessData witness130) = true :=
  Eq.refl true
private theorem scoresRaw130 : scoresCheck 13 4 (witnessData witness130) scaled130.toList = true :=
  Eq.refl true
private theorem marginRaw130 : marginCheck 13 (adjData adj130) scaled130.toList = true :=
  Eq.refl true
private theorem increasingRaw130 : increasing (vertices130.toList.map (vertexKey code130)) = true :=
  Eq.refl true
private theorem edgesRaw130 : ((orderedEdges code130) == edges130) = true :=
  Eq.refl true
private theorem adjRaw130 :
    ((predecessorsFrom code130 vertices130 edges130).toList == adj130.toList) = true :=
  Eq.refl true

private theorem adjChecked130 :
    (letI := codeOrder code130; indexedPredecessors code130.graph) = adj130 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code130 vertices130 increasingRaw130,
    beq_iff_eq.mp edgesRaw130]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw130)

private theorem strict130 :
    4 * codeD code130 < (Fintype.card code130.Vertex - 6) * codeC code130 :=
  MostafaFinal.strict_of_compact code130 adj130 witness130 scaled130 4
    adjChecked130.symm bfsRaw130 scoresRaw130 marginRaw130

private theorem decoded130 : decodeKey 4 [16, 289, 291, 562, 819] = some code130 := by
  have hserial : serialCode code130 = [16, 289, 291, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code130 (by decide) (by decide +kernel)

private def code131 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 0, 4].get⟩
private def adj131 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 9, 12], [1, 6], [5, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness131 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled131 : Vector Nat 13 := #v[0, 19, 39, 20, 33, 5, 4, 8, 13, 9, 1, 1, 9]
private def vertices131 : Vector code131.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code131.extra 4))⟩]
private def edges131 : List (code131.Vertex × code131.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code131.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code131.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code131.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code131.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code131.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code131.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code131.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code131.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw131 : bfsCheck 13 (adjData adj131) (witnessData witness131) = true :=
  Eq.refl true
private theorem scoresRaw131 : scoresCheck 13 1 (witnessData witness131) scaled131.toList = true :=
  Eq.refl true
private theorem marginRaw131 : marginCheck 13 (adjData adj131) scaled131.toList = true :=
  Eq.refl true
private theorem increasingRaw131 : increasing (vertices131.toList.map (vertexKey code131)) = true :=
  Eq.refl true
private theorem edgesRaw131 : ((orderedEdges code131) == edges131) = true :=
  Eq.refl true
private theorem adjRaw131 :
    ((predecessorsFrom code131 vertices131 edges131).toList == adj131.toList) = true :=
  Eq.refl true

private theorem adjChecked131 :
    (letI := codeOrder code131; indexedPredecessors code131.graph) = adj131 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code131 vertices131 increasingRaw131,
    beq_iff_eq.mp edgesRaw131]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw131)

private theorem strict131 :
    4 * codeD code131 < (Fintype.card code131.Vertex - 6) * codeC code131 :=
  MostafaFinal.strict_of_compact code131 adj131 witness131 scaled131 1
    adjChecked131.symm bfsRaw131 scoresRaw131 marginRaw131

private theorem decoded131 : decodeKey 4 [16, 289, 292, 560, 820] = some code131 := by
  have hserial : serialCode code131 = [16, 289, 292, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code131 (by decide) (by decide +kernel)

private def code132 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 1, 3].get⟩
private def adj132 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [9, 10, 12], [1, 6], [5, 7], [6, 8], [2, 7], [2, 4], [4, 11], [10, 12], [4, 11]]
private def witness132 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled132 : Vector Nat 13 := #v[0, 38, 78, 40, 55, 10, 8, 16, 26, 64, 10, 1, 10]
private def vertices132 : Vector code132.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code132.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code132.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code132.extra 4))⟩]
private def edges132 : List (code132.Vertex × code132.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code132.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code132.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code132.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code132.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code132.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code132.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code132.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code132.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code132.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code132.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw132 : bfsCheck 13 (adjData adj132) (witnessData witness132) = true :=
  Eq.refl true
private theorem scoresRaw132 : scoresCheck 13 2 (witnessData witness132) scaled132.toList = true :=
  Eq.refl true
private theorem marginRaw132 : marginCheck 13 (adjData adj132) scaled132.toList = true :=
  Eq.refl true
private theorem increasingRaw132 : increasing (vertices132.toList.map (vertexKey code132)) = true :=
  Eq.refl true
private theorem edgesRaw132 : ((orderedEdges code132) == edges132) = true :=
  Eq.refl true
private theorem adjRaw132 :
    ((predecessorsFrom code132 vertices132 edges132).toList == adj132.toList) = true :=
  Eq.refl true

private theorem adjChecked132 :
    (letI := codeOrder code132; indexedPredecessors code132.graph) = adj132 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code132 vertices132 increasingRaw132,
    beq_iff_eq.mp edgesRaw132]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw132)

private theorem strict132 :
    4 * codeD code132 < (Fintype.card code132.Vertex - 6) * codeC code132 :=
  MostafaFinal.strict_of_compact code132 adj132 witness132 scaled132 2
    adjChecked132.symm bfsRaw132 scoresRaw132 marginRaw132

private theorem decoded132 : decodeKey 4 [16, 289, 292, 561, 819] = some code132 := by
  have hserial : serialCode code132 = [16, 289, 292, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code132 (by decide) (by decide +kernel)

private def code133 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 5, 0, 3].get⟩
private def adj133 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 10, 12], [1, 6], [5, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [4, 11]]
private def witness133 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled133 : Vector Nat 13 := #v[0, 86, 152, 84, 110, 36, 24, 28, 42, 60, 20, 2, 20]
private def vertices133 : Vector code133.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code133.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code133.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code133.extra 4))⟩]
private def edges133 : List (code133.Vertex × code133.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code133.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code133.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code133.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code133.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code133.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code133.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw133 : bfsCheck 13 (adjData adj133) (witnessData witness133) = true :=
  Eq.refl true
private theorem scoresRaw133 : scoresCheck 13 4 (witnessData witness133) scaled133.toList = true :=
  Eq.refl true
private theorem marginRaw133 : marginCheck 13 (adjData adj133) scaled133.toList = true :=
  Eq.refl true
private theorem increasingRaw133 : increasing (vertices133.toList.map (vertexKey code133)) = true :=
  Eq.refl true
private theorem edgesRaw133 : ((orderedEdges code133) == edges133) = true :=
  Eq.refl true
private theorem adjRaw133 :
    ((predecessorsFrom code133 vertices133 edges133).toList == adj133.toList) = true :=
  Eq.refl true

private theorem adjChecked133 :
    (letI := codeOrder code133; indexedPredecessors code133.graph) = adj133 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code133 vertices133 increasingRaw133,
    beq_iff_eq.mp edgesRaw133]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw133)

private theorem strict133 :
    4 * codeD code133 < (Fintype.card code133.Vertex - 6) * codeC code133 :=
  MostafaFinal.strict_of_compact code133 adj133 witness133 scaled133 4
    adjChecked133.symm bfsRaw133 scoresRaw133 marginRaw133

private theorem decoded133 : decodeKey 4 [16, 289, 293, 560, 819] = some code133 := by
  have hserial : serialCode code133 = [16, 289, 293, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code133 (by decide) (by decide +kernel)

private def code134 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 0, 5].get⟩
private def adj134 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 7], [1, 5], [2, 8, 12], [2, 3], [1, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness134 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 4), (7, 4), (4, 2), (6, 2), (3, 2), (5, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled134 : Vector Nat 13 := #v[0, 52, 152, 38, 148, 58, 38, 58, 50, 22, 8, 22, 50]
private def vertices134 : Vector code134.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code134.extra 4))⟩]
private def edges134 : List (code134.Vertex × code134.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code134.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code134.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw134 : bfsCheck 13 (adjData adj134) (witnessData witness134) = true :=
  Eq.refl true
private theorem scoresRaw134 : scoresCheck 13 4 (witnessData witness134) scaled134.toList = true :=
  Eq.refl true
private theorem marginRaw134 : marginCheck 13 (adjData adj134) scaled134.toList = true :=
  Eq.refl true
private theorem increasingRaw134 : increasing (vertices134.toList.map (vertexKey code134)) = true :=
  Eq.refl true
private theorem edgesRaw134 : ((orderedEdges code134) == edges134) = true :=
  Eq.refl true
private theorem adjRaw134 :
    ((predecessorsFrom code134 vertices134 edges134).toList == adj134.toList) = true :=
  Eq.refl true

private theorem adjChecked134 :
    (letI := codeOrder code134; indexedPredecessors code134.graph) = adj134 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code134 vertices134 increasingRaw134,
    beq_iff_eq.mp edgesRaw134]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw134)

private theorem strict134 :
    4 * codeD code134 < (Fintype.card code134.Vertex - 6) * codeC code134 :=
  MostafaFinal.strict_of_compact code134 adj134 witness134 scaled134 4
    adjChecked134.symm bfsRaw134 scoresRaw134 marginRaw134

private theorem decoded134 : decodeKey 4 [16, 290, 290, 560, 821] = some code134 := by
  have hserial : serialCode code134 = [16, 290, 290, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code134 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 291, 562, 819],
  [16, 289, 292, 560, 820],
  [16, 289, 292, 561, 819],
  [16, 289, 293, 560, 819],
  [16, 290, 290, 560, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code130, code131, code132, code133, code134] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded130, decoded131, decoded132, decoded133, decoded134]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict130
  · exact strict131
  · exact strict132
  · exact strict133
  · exact strict134

end ScoreK4From0130To0135
