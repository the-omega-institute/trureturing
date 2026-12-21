/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0055To0060
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for five six-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK6From0055To0060

private def code55 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[1, 1, 0, 0, 0, 0, 2].get⟩
private def adj55 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 6], [2, 5], [3, 4, 7], [3, 7, 8], [5, 6, 9], [6, 9], [7, 8]]
private def witness55 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 3)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 3), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 3)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 3), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 3), (2, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (5, 3), (2, 1), (4, 3), (3, 3), (1, 1), (2, 2), (0, 1), (1, 1)], #v[(5, 3), (4, 3), (4, 1), (3, 3), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1)]]
private def scaled55 : Vector Nat 10 := #v[0, 48, 0, 99, 48, 99, 54, 54, 9, 9]
private def vertices55 : Vector code55.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code55.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code55.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code55.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code55.extra 6))⟩]
private def edges55 : List (code55.Vertex × code55.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code55.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code55.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code55.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code55.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code55.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code55.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code55.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code55.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw55 : bfsCheck 10 (adjData adj55) (witnessData witness55) = true :=
  Eq.refl true
private theorem scoresRaw55 : scoresCheck 10 6 (witnessData witness55) scaled55.toList = true :=
  Eq.refl true
private theorem marginRaw55 : marginCheck 10 (adjData adj55) scaled55.toList = true :=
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
  MostafaFinal.strict_of_compact code55 adj55 witness55 scaled55 6
    adjChecked55.symm bfsRaw55 scoresRaw55 marginRaw55

private theorem decoded55 : decodeKey 6 [33, 305, 560, 576, 848, 1104, 1106] = some code55 := by
  have hserial : serialCode code55 = [33, 305, 560, 576, 848, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code55 (by decide) (by decide +kernel)

private def code56 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[1, 1, 0, 0, 0, 1, 1].get⟩
private def adj56 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 6], [2, 5], [3, 4, 7], [3, 8, 9], [5, 8, 9], [6, 7], [6, 7]]
private def witness56 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1)]]
private def scaled56 : Vector Nat 10 := #v[0, 16, 0, 34, 16, 34, 13, 13, 1, 1]
private def vertices56 : Vector code56.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code56.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code56.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code56.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code56.extra 6))⟩]
private def edges56 : List (code56.Vertex × code56.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code56.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code56.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code56.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code56.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code56.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code56.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code56.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code56.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw56 : bfsCheck 10 (adjData adj56) (witnessData witness56) = true :=
  Eq.refl true
private theorem scoresRaw56 : scoresCheck 10 2 (witnessData witness56) scaled56.toList = true :=
  Eq.refl true
private theorem marginRaw56 : marginCheck 10 (adjData adj56) scaled56.toList = true :=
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

private theorem decoded56 : decodeKey 6 [33, 305, 560, 576, 848, 1105, 1105] = some code56 := by
  have hserial : serialCode code56 = [33, 305, 560, 576, 848, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code56 (by decide) (by decide +kernel)

private def code57 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 4, 5, 5, 5].get, #v[0, 0, 0, 2, 0, 2, 0].get⟩
private def adj57 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 8], [2, 5, 7], [3, 4, 9], [2, 7], [4, 6], [3, 9], [5, 8]]
private def witness57 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (5, 2), (4, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (3, 2)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (4, 2), (3, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (2, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (5, 4), (4, 2)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (5, 4), (4, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]
private def scaled57 : Vector Nat 10 := #v[0, 0, 44, 44, 84, 84, 4, 12, 4, 12]
private def vertices57 : Vector code57.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code57.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code57.extra 5))⟩]
private def edges57 : List (code57.Vertex × code57.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code57.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code57.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code57.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code57.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw57 : bfsCheck 10 (adjData adj57) (witnessData witness57) = true :=
  Eq.refl true
private theorem scoresRaw57 : scoresCheck 10 4 (witnessData witness57) scaled57.toList = true :=
  Eq.refl true
private theorem marginRaw57 : marginCheck 10 (adjData adj57) scaled57.toList = true :=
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
  MostafaFinal.strict_of_compact code57 adj57 witness57 scaled57 4
    adjChecked57.symm bfsRaw57 scoresRaw57 marginRaw57

private theorem decoded57 : decodeKey 6 [32, 304, 576, 578, 848, 850, 1104] = some code57 := by
  have hserial : serialCode code57 = [32, 304, 576, 578, 848, 850, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code57 (by decide) (by decide +kernel)

private def code58 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 4, 5, 5, 5].get, #v[0, 0, 0, 2, 1, 1, 0].get⟩
private def adj58 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 8, 9], [2, 5, 7], [4, 8, 9], [2, 7], [4, 6], [3, 5], [3, 5]]
private def witness58 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (4, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (6, 4), (5, 2), (2, 1), (2, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (3, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (3, 2), (2, 2), (5, 4), (4, 2), (1, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 2), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (6, 4), (1, 1), (5, 4), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (4, 2)], #v[(3, 2), (5, 2), (2, 2), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (2, 2)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 2), (0, 1)]]
private def scaled58 : Vector Nat 10 := #v[0, 0, 44, 34, 84, 82, 4, 12, 24, 24]
private def vertices58 : Vector code58.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code58.extra 5))⟩]
private def edges58 : List (code58.Vertex × code58.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code58.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code58.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw58 : bfsCheck 10 (adjData adj58) (witnessData witness58) = true :=
  Eq.refl true
private theorem scoresRaw58 : scoresCheck 10 4 (witnessData witness58) scaled58.toList = true :=
  Eq.refl true
private theorem marginRaw58 : marginCheck 10 (adjData adj58) scaled58.toList = true :=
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

private theorem decoded58 : decodeKey 6 [32, 304, 576, 578, 849, 849, 1104] = some code58 := by
  have hserial : serialCode code58 = [32, 304, 576, 578, 849, 849, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code58 (by decide) (by decide +kernel)

private def code59 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 4, 5, 5, 5].get, #v[0, 0, 1, 1, 1, 1, 0].get⟩
private def adj59 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 8, 9], [5, 6, 7], [4, 8, 9], [2, 4], [2, 4], [3, 5], [3, 5]]
private def witness59 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 4), (1, 1), (6, 4), (3, 2), (4, 2), (2, 1), (2, 1), (5, 2), (5, 2)], #v[(7, 4), (0, 1), (6, 4), (1, 1), (4, 2), (3, 2), (5, 2), (5, 2), (2, 1), (2, 1)], #v[(1, 1), (6, 4), (0, 1), (5, 4), (2, 2), (3, 2), (1, 1), (1, 1), (4, 2), (4, 2)], #v[(6, 4), (1, 1), (5, 4), (0, 1), (3, 2), (2, 2), (4, 2), (4, 2), (1, 1), (1, 1)], #v[(3, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 2), (3, 2), (3, 2), (2, 2), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (1, 1), (2, 1), (0, 1), (2, 2), (3, 1), (3, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (1, 1), (2, 1), (2, 2), (0, 1), (3, 1), (3, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (2, 2)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 2), (0, 1)]]
private def scaled59 : Vector Nat 10 := #v[0, 0, 34, 34, 82, 82, 24, 24, 24, 24]
private def vertices59 : Vector code59.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code59.extra 5))⟩]
private def edges59 : List (code59.Vertex × code59.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code59.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code59.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw59 : bfsCheck 10 (adjData adj59) (witnessData witness59) = true :=
  Eq.refl true
private theorem scoresRaw59 : scoresCheck 10 4 (witnessData witness59) scaled59.toList = true :=
  Eq.refl true
private theorem marginRaw59 : marginCheck 10 (adjData adj59) scaled59.toList = true :=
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
  MostafaFinal.strict_of_compact code59 adj59 witness59 scaled59 4
    adjChecked59.symm bfsRaw59 scoresRaw59 marginRaw59

private theorem decoded59 : decodeKey 6 [32, 304, 577, 577, 849, 849, 1104] = some code59 := by
  have hserial : serialCode code59 = [32, 304, 577, 577, 849, 849, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code59 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [33, 305, 560, 576, 848, 1104, 1106],
  [33, 305, 560, 576, 848, 1105, 1105],
  [32, 304, 576, 578, 848, 850, 1104],
  [32, 304, 576, 578, 849, 849, 1104],
  [32, 304, 577, 577, 849, 849, 1104]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code55, code56, code57, code58, code59] := by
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

end ScoreK6From0055To0060
