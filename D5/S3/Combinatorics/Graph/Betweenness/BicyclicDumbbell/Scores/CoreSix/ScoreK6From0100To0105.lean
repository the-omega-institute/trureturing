/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0100To0105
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

namespace ScoreK6From0100To0105

private def code100 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 1, 2, 0, 0, 0].get⟩
private def adj100 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 7, 8], [1, 4], [3, 5, 6], [4, 6, 7], [4, 5, 9], [2, 5], [2, 9], [6, 8]]
private def witness100 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1)]]
private def scaled100 : Vector Nat 10 := #v[0, 0, 20, 16, 28, 23, 16, 19, 7, 11]
private def vertices100 : Vector code100.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code100.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code100.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code100.extra 3))⟩]
private def edges100 : List (code100.Vertex × code100.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code100.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code100.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code100.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code100.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code100.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code100.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw100 : bfsCheck 10 (adjData adj100) (witnessData witness100) = true :=
  Eq.refl true
private theorem scoresRaw100 : scoresCheck 10 2 (witnessData witness100) scaled100.toList = true :=
  Eq.refl true
private theorem marginRaw100 : marginCheck 10 (adjData adj100) scaled100.toList = true :=
  Eq.refl true
private theorem increasingRaw100 : increasing (vertices100.toList.map (vertexKey code100)) = true :=
  Eq.refl true
private theorem edgesRaw100 : ((orderedEdges code100) == edges100) = true :=
  Eq.refl true
private theorem adjRaw100 :
    ((predecessorsFrom code100 vertices100 edges100).toList == adj100.toList) = true :=
  Eq.refl true

private theorem adjChecked100 :
    (letI := codeOrder code100; indexedPredecessors code100.graph) = adj100 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code100 vertices100 increasingRaw100,
    beq_iff_eq.mp edgesRaw100]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw100)

private theorem strict100 :
    4 * codeD code100 < (Fintype.card code100.Vertex - 6) * codeC code100 :=
  MostafaFinal.strict_of_compact code100 adj100 witness100 scaled100 2
    adjChecked100.symm bfsRaw100 scoresRaw100 marginRaw100

private theorem decoded100 : decodeKey 6 [32, 305, 577, 594, 832, 848, 1104] = some code100 := by
  have hserial : serialCode code100 = [32, 305, 577, 594, 832, 848, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code100 (by decide) (by decide +kernel)

private def code101 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 0, 0, 0, 2].get⟩
private def adj101 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [5, 6, 7], [3, 4], [2, 4, 8], [2, 4, 9], [6, 9], [7, 8]]
private def witness101 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (2, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1)]]
private def scaled101 : Vector Nat 10 := #v[0, 0, 17, 16, 37, 28, 20, 20, 2, 2]
private def vertices101 : Vector code101.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code101.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code101.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code101.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code101.extra 6))⟩]
private def edges101 : List (code101.Vertex × code101.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code101.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code101.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code101.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code101.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code101.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code101.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code101.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code101.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw101 : bfsCheck 10 (adjData adj101) (witnessData witness101) = true :=
  Eq.refl true
private theorem scoresRaw101 : scoresCheck 10 2 (witnessData witness101) scaled101.toList = true :=
  Eq.refl true
private theorem marginRaw101 : marginCheck 10 (adjData adj101) scaled101.toList = true :=
  Eq.refl true
private theorem increasingRaw101 : increasing (vertices101.toList.map (vertexKey code101)) = true :=
  Eq.refl true
private theorem edgesRaw101 : ((orderedEdges code101) == edges101) = true :=
  Eq.refl true
private theorem adjRaw101 :
    ((predecessorsFrom code101 vertices101 edges101).toList == adj101.toList) = true :=
  Eq.refl true

private theorem adjChecked101 :
    (letI := codeOrder code101; indexedPredecessors code101.graph) = adj101 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code101 vertices101 increasingRaw101,
    beq_iff_eq.mp edgesRaw101]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw101)

private theorem strict101 :
    4 * codeD code101 < (Fintype.card code101.Vertex - 6) * codeC code101 :=
  MostafaFinal.strict_of_compact code101 adj101 witness101 scaled101 2
    adjChecked101.symm bfsRaw101 scoresRaw101 marginRaw101

private theorem decoded101 : decodeKey 6 [32, 306, 576, 592, 832, 848, 1106] = some code101 := by
  have hserial : serialCode code101 = [32, 306, 576, 592, 832, 848, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code101 (by decide) (by decide +kernel)

private def code102 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 0, 0, 1, 1].get⟩
private def adj102 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [5, 6, 8], [3, 4], [2, 4, 9], [2, 8, 9], [4, 7], [6, 7]]
private def witness102 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 2)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 2)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 2), (5, 1), (2, 2), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1)]]
private def scaled102 : Vector Nat 10 := #v[0, 0, 17, 16, 38, 28, 26, 8, 8, 1]
private def vertices102 : Vector code102.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code102.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code102.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code102.extra 6))⟩]
private def edges102 : List (code102.Vertex × code102.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code102.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code102.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code102.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code102.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code102.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code102.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw102 : bfsCheck 10 (adjData adj102) (witnessData witness102) = true :=
  Eq.refl true
private theorem scoresRaw102 : scoresCheck 10 2 (witnessData witness102) scaled102.toList = true :=
  Eq.refl true
private theorem marginRaw102 : marginCheck 10 (adjData adj102) scaled102.toList = true :=
  Eq.refl true
private theorem increasingRaw102 : increasing (vertices102.toList.map (vertexKey code102)) = true :=
  Eq.refl true
private theorem edgesRaw102 : ((orderedEdges code102) == edges102) = true :=
  Eq.refl true
private theorem adjRaw102 :
    ((predecessorsFrom code102 vertices102 edges102).toList == adj102.toList) = true :=
  Eq.refl true

private theorem adjChecked102 :
    (letI := codeOrder code102; indexedPredecessors code102.graph) = adj102 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code102 vertices102 increasingRaw102,
    beq_iff_eq.mp edgesRaw102]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw102)

private theorem strict102 :
    4 * codeD code102 < (Fintype.card code102.Vertex - 6) * codeC code102 :=
  MostafaFinal.strict_of_compact code102 adj102 witness102 scaled102 2
    adjChecked102.symm bfsRaw102 scoresRaw102 marginRaw102

private theorem decoded102 : decodeKey 6 [32, 306, 576, 592, 832, 849, 1105] = some code102 := by
  have hserial : serialCode code102 = [32, 306, 576, 592, 832, 849, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code102 (by decide) (by decide +kernel)

private def code103 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 0, 0, 2, 0].get⟩
private def adj103 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [5, 6, 8], [3, 4], [2, 4, 7], [2, 6, 9], [4, 9], [7, 8]]
private def witness103 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1)]]
private def scaled103 : Vector Nat 10 := #v[0, 0, 16, 16, 40, 28, 26, 8, 8, 4]
private def vertices103 : Vector code103.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code103.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code103.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩]
private def edges103 : List (code103.Vertex × code103.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code103.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code103.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code103.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code103.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw103 : bfsCheck 10 (adjData adj103) (witnessData witness103) = true :=
  Eq.refl true
private theorem scoresRaw103 : scoresCheck 10 2 (witnessData witness103) scaled103.toList = true :=
  Eq.refl true
private theorem marginRaw103 : marginCheck 10 (adjData adj103) scaled103.toList = true :=
  Eq.refl true
private theorem increasingRaw103 : increasing (vertices103.toList.map (vertexKey code103)) = true :=
  Eq.refl true
private theorem edgesRaw103 : ((orderedEdges code103) == edges103) = true :=
  Eq.refl true
private theorem adjRaw103 :
    ((predecessorsFrom code103 vertices103 edges103).toList == adj103.toList) = true :=
  Eq.refl true

private theorem adjChecked103 :
    (letI := codeOrder code103; indexedPredecessors code103.graph) = adj103 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code103 vertices103 increasingRaw103,
    beq_iff_eq.mp edgesRaw103]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw103)

private theorem strict103 :
    4 * codeD code103 < (Fintype.card code103.Vertex - 6) * codeC code103 :=
  MostafaFinal.strict_of_compact code103 adj103 witness103 scaled103 2
    adjChecked103.symm bfsRaw103 scoresRaw103 marginRaw103

private theorem decoded103 : decodeKey 6 [32, 306, 576, 592, 832, 850, 1104] = some code103 := by
  have hserial : serialCode code103 = [32, 306, 576, 592, 832, 850, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code103 (by decide) (by decide +kernel)

private def code104 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 0, 1, 1, 0].get⟩
private def adj104 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [5, 8, 9], [3, 4], [2, 7, 8], [2, 6, 9], [4, 6], [4, 7]]
private def witness104 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 2), (1, 1), (6, 2), (4, 2), (5, 2), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (0, 1), (6, 2), (1, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (4, 1)], #v[(1, 1), (6, 2), (0, 1), (5, 2), (3, 2), (4, 2), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 2), (1, 1), (5, 2), (0, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (3, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]
private def scaled104 : Vector Nat 10 := #v[0, 0, 16, 16, 38, 28, 14, 14, 16, 16]
private def vertices104 : Vector code104.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code104.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code104.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩]
private def edges104 : List (code104.Vertex × code104.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code104.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code104.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code104.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code104.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw104 : bfsCheck 10 (adjData adj104) (witnessData witness104) = true :=
  Eq.refl true
private theorem scoresRaw104 : scoresCheck 10 2 (witnessData witness104) scaled104.toList = true :=
  Eq.refl true
private theorem marginRaw104 : marginCheck 10 (adjData adj104) scaled104.toList = true :=
  Eq.refl true
private theorem increasingRaw104 : increasing (vertices104.toList.map (vertexKey code104)) = true :=
  Eq.refl true
private theorem edgesRaw104 : ((orderedEdges code104) == edges104) = true :=
  Eq.refl true
private theorem adjRaw104 :
    ((predecessorsFrom code104 vertices104 edges104).toList == adj104.toList) = true :=
  Eq.refl true

private theorem adjChecked104 :
    (letI := codeOrder code104; indexedPredecessors code104.graph) = adj104 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code104 vertices104 increasingRaw104,
    beq_iff_eq.mp edgesRaw104]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw104)

private theorem strict104 :
    4 * codeD code104 < (Fintype.card code104.Vertex - 6) * codeC code104 :=
  MostafaFinal.strict_of_compact code104 adj104 witness104 scaled104 2
    adjChecked104.symm bfsRaw104 scoresRaw104 marginRaw104

private theorem decoded104 : decodeKey 6 [32, 306, 576, 592, 833, 849, 1104] = some code104 := by
  have hserial : serialCode code104 = [32, 306, 576, 592, 833, 849, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code104 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 305, 577, 594, 832, 848, 1104],
  [32, 306, 576, 592, 832, 848, 1106],
  [32, 306, 576, 592, 832, 849, 1105],
  [32, 306, 576, 592, 832, 850, 1104],
  [32, 306, 576, 592, 833, 849, 1104]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code100, code101, code102, code103, code104] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded100, decoded101, decoded102, decoded103, decoded104]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict100
  · exact strict101
  · exact strict102
  · exact strict103
  · exact strict104

end ScoreK6From0100To0105
