/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0055To0060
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

namespace ScoreK4From0055To0060

private def code55 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 1, 4].get⟩
private def adj55 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 7], [7, 8, 11], [1, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [3, 10]]
private def witness55 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled55 : Vector Nat 12 := #v[0, 17, 32, 29, 2, 1, 7, 30, 8, 1, 1, 8]
private def vertices55 : Vector code55.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code55.extra 4))⟩]
private def edges55 : List (code55.Vertex × code55.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw55 : bfsCheck 12 (adjData adj55) (witnessData witness55) = true :=
  Eq.refl true
private theorem scoresRaw55 : scoresCheck 12 1 (witnessData witness55) scaled55.toList = true :=
  Eq.refl true
private theorem marginRaw55 : marginCheck 12 (adjData adj55) scaled55.toList = true :=
  Eq.refl true
private theorem increasingRaw55 : increasing (vertices55.toList.map (vertexKey code55)) = true :=
  Eq.refl true
private theorem edgesRaw55 : ((orderedEdges code55) == edges55) = true :=
  Eq.refl true
private theorem adjRaw55 :
    ((predecessorsFrom code55 vertices55 edges55).toList == adj55.toList) = true :=
  Eq.refl true

private theorem adjChecked55 :
    (letI := codeOrder code55; indexedPredecessors code55.graph) = adj55 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code55 vertices55 increasingRaw55,
    beq_iff_eq.mp edgesRaw55]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw55)

private theorem strict55 :
    4 * codeD code55 < (Fintype.card code55.Vertex - 6) * codeC code55 :=
  MostafaFinal.strict_of_compact code55 adj55 witness55 scaled55 1
    adjChecked55.symm bfsRaw55 scoresRaw55 marginRaw55

private theorem decoded55 : decodeKey 4 [16, 288, 291, 561, 820] = some code55 := by
  have hserial : serialCode code55 = [16, 288, 291, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code55 (by decide) (by decide +kernel)

private def code56 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 2, 3].get⟩
private def adj56 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 7], [8, 9, 11], [1, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [3, 10]]
private def witness56 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled56 : Vector Nat 12 := #v[0, 34, 64, 49, 4, 2, 14, 60, 56, 9, 1, 9]
private def vertices56 : Vector code56.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code56.extra 4))⟩]
private def edges56 : List (code56.Vertex × code56.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code56.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code56.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw56 : bfsCheck 12 (adjData adj56) (witnessData witness56) = true :=
  Eq.refl true
private theorem scoresRaw56 : scoresCheck 12 2 (witnessData witness56) scaled56.toList = true :=
  Eq.refl true
private theorem marginRaw56 : marginCheck 12 (adjData adj56) scaled56.toList = true :=
  Eq.refl true
private theorem increasingRaw56 : increasing (vertices56.toList.map (vertexKey code56)) = true :=
  Eq.refl true
private theorem edgesRaw56 : ((orderedEdges code56) == edges56) = true :=
  Eq.refl true
private theorem adjRaw56 :
    ((predecessorsFrom code56 vertices56 edges56).toList == adj56.toList) = true :=
  Eq.refl true

private theorem adjChecked56 :
    (letI := codeOrder code56; indexedPredecessors code56.graph) = adj56 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code56 vertices56 increasingRaw56,
    beq_iff_eq.mp edgesRaw56]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw56)

private theorem strict56 :
    4 * codeD code56 < (Fintype.card code56.Vertex - 6) * codeC code56 :=
  MostafaFinal.strict_of_compact code56 adj56 witness56 scaled56 2
    adjChecked56.symm bfsRaw56 scoresRaw56 marginRaw56

private theorem decoded56 : decodeKey 4 [16, 288, 291, 562, 819] = some code56 := by
  have hserial : serialCode code56 = [16, 288, 291, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code56 (by decide) (by decide +kernel)

private def code57 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 0, 4].get⟩
private def adj57 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 8, 11], [1, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [3, 10]]
private def witness57 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled57 : Vector Nat 12 := #v[0, 39, 67, 58, 12, 5, 9, 20, 16, 2, 2, 16]
private def vertices57 : Vector code57.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code57.extra 4))⟩]
private def edges57 : List (code57.Vertex × code57.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw57 : bfsCheck 12 (adjData adj57) (witnessData witness57) = true :=
  Eq.refl true
private theorem scoresRaw57 : scoresCheck 12 2 (witnessData witness57) scaled57.toList = true :=
  Eq.refl true
private theorem marginRaw57 : marginCheck 12 (adjData adj57) scaled57.toList = true :=
  Eq.refl true
private theorem increasingRaw57 : increasing (vertices57.toList.map (vertexKey code57)) = true :=
  Eq.refl true
private theorem edgesRaw57 : ((orderedEdges code57) == edges57) = true :=
  Eq.refl true
private theorem adjRaw57 :
    ((predecessorsFrom code57 vertices57 edges57).toList == adj57.toList) = true :=
  Eq.refl true

private theorem adjChecked57 :
    (letI := codeOrder code57; indexedPredecessors code57.graph) = adj57 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code57 vertices57 increasingRaw57,
    beq_iff_eq.mp edgesRaw57]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw57)

private theorem strict57 :
    4 * codeD code57 < (Fintype.card code57.Vertex - 6) * codeC code57 :=
  MostafaFinal.strict_of_compact code57 adj57 witness57 scaled57 2
    adjChecked57.symm bfsRaw57 scoresRaw57 marginRaw57

private theorem decoded57 : decodeKey 4 [16, 288, 292, 560, 820] = some code57 := by
  have hserial : serialCode code57 = [16, 288, 292, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code57 (by decide) (by decide +kernel)

private def code58 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 1, 3].get⟩
private def adj58 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 7, 8], [8, 9, 11], [1, 5], [4, 6], [5, 7], [2, 6], [2, 3], [3, 10], [9, 11], [3, 10]]
private def witness58 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled58 : Vector Nat 12 := #v[0, 78, 134, 98, 24, 10, 18, 40, 112, 18, 2, 18]
private def vertices58 : Vector code58.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code58.extra 4))⟩]
private def edges58 : List (code58.Vertex × code58.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw58 : bfsCheck 12 (adjData adj58) (witnessData witness58) = true :=
  Eq.refl true
private theorem scoresRaw58 : scoresCheck 12 4 (witnessData witness58) scaled58.toList = true :=
  Eq.refl true
private theorem marginRaw58 : marginCheck 12 (adjData adj58) scaled58.toList = true :=
  Eq.refl true
private theorem increasingRaw58 : increasing (vertices58.toList.map (vertexKey code58)) = true :=
  Eq.refl true
private theorem edgesRaw58 : ((orderedEdges code58) == edges58) = true :=
  Eq.refl true
private theorem adjRaw58 :
    ((predecessorsFrom code58 vertices58 edges58).toList == adj58.toList) = true :=
  Eq.refl true

private theorem adjChecked58 :
    (letI := codeOrder code58; indexedPredecessors code58.graph) = adj58 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code58 vertices58 increasingRaw58,
    beq_iff_eq.mp edgesRaw58]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw58)

private theorem strict58 :
    4 * codeD code58 < (Fintype.card code58.Vertex - 6) * codeC code58 :=
  MostafaFinal.strict_of_compact code58 adj58 witness58 scaled58 4
    adjChecked58.symm bfsRaw58 scoresRaw58 marginRaw58

private theorem decoded58 : decodeKey 4 [16, 288, 292, 561, 819] = some code58 := by
  have hserial : serialCode code58 = [16, 288, 292, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code58 (by decide) (by decide +kernel)

private def code59 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 0, 3].get⟩
private def adj59 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 9, 11], [1, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [3, 10]]
private def witness59 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled59 : Vector Nat 12 := #v[0, 42, 66, 49, 18, 8, 6, 14, 24, 9, 1, 9]
private def vertices59 : Vector code59.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code59.extra 4))⟩]
private def edges59 : List (code59.Vertex × code59.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code59.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code59.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw59 : bfsCheck 12 (adjData adj59) (witnessData witness59) = true :=
  Eq.refl true
private theorem scoresRaw59 : scoresCheck 12 2 (witnessData witness59) scaled59.toList = true :=
  Eq.refl true
private theorem marginRaw59 : marginCheck 12 (adjData adj59) scaled59.toList = true :=
  Eq.refl true
private theorem increasingRaw59 : increasing (vertices59.toList.map (vertexKey code59)) = true :=
  Eq.refl true
private theorem edgesRaw59 : ((orderedEdges code59) == edges59) = true :=
  Eq.refl true
private theorem adjRaw59 :
    ((predecessorsFrom code59 vertices59 edges59).toList == adj59.toList) = true :=
  Eq.refl true

private theorem adjChecked59 :
    (letI := codeOrder code59; indexedPredecessors code59.graph) = adj59 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code59 vertices59 increasingRaw59,
    beq_iff_eq.mp edgesRaw59]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw59)

private theorem strict59 :
    4 * codeD code59 < (Fintype.card code59.Vertex - 6) * codeC code59 :=
  MostafaFinal.strict_of_compact code59 adj59 witness59 scaled59 2
    adjChecked59.symm bfsRaw59 scoresRaw59 marginRaw59

private theorem decoded59 : decodeKey 4 [16, 288, 293, 560, 819] = some code59 := by
  have hserial : serialCode code59 = [16, 288, 293, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code59 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 291, 561, 820],
  [16, 288, 291, 562, 819],
  [16, 288, 292, 560, 820],
  [16, 288, 292, 561, 819],
  [16, 288, 293, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code55, code56, code57, code58, code59] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded55, decoded56, decoded57, decoded58, decoded59]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict55
  · exact strict56
  · exact strict57
  · exact strict58
  · exact strict59

end ScoreK4From0055To0060
