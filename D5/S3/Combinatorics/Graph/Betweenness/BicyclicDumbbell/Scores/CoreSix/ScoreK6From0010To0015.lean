/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0010To0015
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

namespace ScoreK6From0010To0015

private def code10 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 0, 1, 2].get⟩
private def adj10 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 5, 6], [3, 7, 8], [3, 7, 9], [2, 3], [4, 5], [4, 9], [5, 8]]
private def witness10 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (3, 1)], #v[(5, 2), (5, 2), (4, 2), (2, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled10 : Vector Nat 10 := #v[0, 0, 30, 41, 17, 17, 36, 1, 2, 2]
private def vertices10 : Vector code10.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code10.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code10.extra 6))⟩]
private def edges10 : List (code10.Vertex × code10.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code10.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code10.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code10.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code10.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw10 : bfsCheck 10 (adjData adj10) (witnessData witness10) = true :=
  Eq.refl true
private theorem scoresRaw10 : scoresCheck 10 2 (witnessData witness10) scaled10.toList = true :=
  Eq.refl true
private theorem marginRaw10 : marginCheck 10 (adjData adj10) scaled10.toList = true :=
  Eq.refl true
private theorem increasingRaw10 : increasing (vertices10.toList.map (vertexKey code10)) = true :=
  Eq.refl true
private theorem edgesRaw10 : ((orderedEdges code10) == edges10) = true :=
  Eq.refl true
private theorem adjRaw10 :
    ((predecessorsFrom code10 vertices10 edges10).toList == adj10.toList) = true :=
  Eq.refl true

private theorem adjChecked10 :
    (letI := codeOrder code10; indexedPredecessors code10.graph) = adj10 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code10 vertices10 increasingRaw10,
    beq_iff_eq.mp edgesRaw10]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw10)

private theorem strict10 :
    4 * codeD code10 < (Fintype.card code10.Vertex - 6) * codeC code10 :=
  MostafaFinal.strict_of_compact code10 adj10 witness10 scaled10 2
    adjChecked10.symm bfsRaw10 scoresRaw10 marginRaw10

private theorem decoded10 : decodeKey 6 [32, 288, 561, 832, 848, 1105, 1106] = some code10 := by
  have hserial : serialCode code10 = [32, 288, 561, 832, 848, 1105, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code10 (by decide) (by decide +kernel)

private def code11 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 1, 0, 2].get⟩
private def adj11 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 6, 7], [3, 5, 8], [4, 7, 9], [2, 3], [3, 5], [4, 9], [5, 8]]
private def witness11 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 3)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 2)], #v[(5, 2), (5, 2), (4, 2), (2, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 3), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (2, 2), (3, 1), (3, 3), (0, 1), (1, 1)], #v[(6, 3), (6, 3), (5, 3), (3, 3), (2, 2), (1, 1), (4, 3), (2, 1), (1, 1), (0, 1)]]
private def scaled11 : Vector Nat 10 := #v[0, 0, 90, 125, 72, 36, 108, 25, 13, 5]
private def vertices11 : Vector code11.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code11.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code11.extra 6))⟩]
private def edges11 : List (code11.Vertex × code11.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code11.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code11.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code11.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code11.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw11 : bfsCheck 10 (adjData adj11) (witnessData witness11) = true :=
  Eq.refl true
private theorem scoresRaw11 : scoresCheck 10 6 (witnessData witness11) scaled11.toList = true :=
  Eq.refl true
private theorem marginRaw11 : marginCheck 10 (adjData adj11) scaled11.toList = true :=
  Eq.refl true
private theorem increasingRaw11 : increasing (vertices11.toList.map (vertexKey code11)) = true :=
  Eq.refl true
private theorem edgesRaw11 : ((orderedEdges code11) == edges11) = true :=
  Eq.refl true
private theorem adjRaw11 :
    ((predecessorsFrom code11 vertices11 edges11).toList == adj11.toList) = true :=
  Eq.refl true

private theorem adjChecked11 :
    (letI := codeOrder code11; indexedPredecessors code11.graph) = adj11 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code11 vertices11 increasingRaw11,
    beq_iff_eq.mp edgesRaw11]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw11)

private theorem strict11 :
    4 * codeD code11 < (Fintype.card code11.Vertex - 6) * codeC code11 :=
  MostafaFinal.strict_of_compact code11 adj11 witness11 scaled11 6
    adjChecked11.symm bfsRaw11 scoresRaw11 marginRaw11

private theorem decoded11 : decodeKey 6 [32, 288, 561, 832, 849, 1104, 1106] = some code11 := by
  have hserial : serialCode code11 = [32, 288, 561, 832, 849, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code11 (by decide) (by decide +kernel)

private def code12 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 1, 1, 1].get⟩
private def adj12 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 6, 7], [3, 8, 9], [7, 8, 9], [2, 3], [3, 5], [4, 5], [4, 5]]
private def witness12 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (0, 1), (3, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled12 : Vector Nat 10 := #v[0, 0, 30, 42, 21, 5, 36, 10, 1, 1]
private def vertices12 : Vector code12.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code12.extra 6))⟩]
private def edges12 : List (code12.Vertex × code12.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code12.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code12.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw12 : bfsCheck 10 (adjData adj12) (witnessData witness12) = true :=
  Eq.refl true
private theorem scoresRaw12 : scoresCheck 10 2 (witnessData witness12) scaled12.toList = true :=
  Eq.refl true
private theorem marginRaw12 : marginCheck 10 (adjData adj12) scaled12.toList = true :=
  Eq.refl true
private theorem increasingRaw12 : increasing (vertices12.toList.map (vertexKey code12)) = true :=
  Eq.refl true
private theorem edgesRaw12 : ((orderedEdges code12) == edges12) = true :=
  Eq.refl true
private theorem adjRaw12 :
    ((predecessorsFrom code12 vertices12 edges12).toList == adj12.toList) = true :=
  Eq.refl true

private theorem adjChecked12 :
    (letI := codeOrder code12; indexedPredecessors code12.graph) = adj12 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code12 vertices12 increasingRaw12,
    beq_iff_eq.mp edgesRaw12]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw12)

private theorem strict12 :
    4 * codeD code12 < (Fintype.card code12.Vertex - 6) * codeC code12 :=
  MostafaFinal.strict_of_compact code12 adj12 witness12 scaled12 2
    adjChecked12.symm bfsRaw12 scoresRaw12 marginRaw12

private theorem decoded12 : decodeKey 6 [32, 288, 561, 832, 849, 1105, 1105] = some code12 := by
  have hserial : serialCode code12 = [32, 288, 561, 832, 849, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code12 (by decide) (by decide +kernel)

private def code13 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 2, 0, 0, 0, 2].get⟩
private def adj13 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 5, 7], [3, 5, 8], [3, 4, 9], [2, 7], [3, 6], [4, 9], [5, 8]]
private def witness13 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1)], #v[(2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1)], #v[(1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (5, 1)], #v[(4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (2, 2), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (6, 1), (5, 1), (2, 1), (2, 2), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]
private def scaled13 : Vector Nat 10 := #v[0, 0, 30, 40, 13, 13, 36, 40, 1, 1]
private def vertices13 : Vector code13.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code13.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code13.extra 6))⟩]
private def edges13 : List (code13.Vertex × code13.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code13.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code13.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code13.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code13.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw13 : bfsCheck 10 (adjData adj13) (witnessData witness13) = true :=
  Eq.refl true
private theorem scoresRaw13 : scoresCheck 10 2 (witnessData witness13) scaled13.toList = true :=
  Eq.refl true
private theorem marginRaw13 : marginCheck 10 (adjData adj13) scaled13.toList = true :=
  Eq.refl true
private theorem increasingRaw13 : increasing (vertices13.toList.map (vertexKey code13)) = true :=
  Eq.refl true
private theorem edgesRaw13 : ((orderedEdges code13) == edges13) = true :=
  Eq.refl true
private theorem adjRaw13 :
    ((predecessorsFrom code13 vertices13 edges13).toList == adj13.toList) = true :=
  Eq.refl true

private theorem adjChecked13 :
    (letI := codeOrder code13; indexedPredecessors code13.graph) = adj13 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code13 vertices13 increasingRaw13,
    beq_iff_eq.mp edgesRaw13]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw13)

private theorem strict13 :
    4 * codeD code13 < (Fintype.card code13.Vertex - 6) * codeC code13 :=
  MostafaFinal.strict_of_compact code13 adj13 witness13 scaled13 2
    adjChecked13.symm bfsRaw13 scoresRaw13 marginRaw13

private theorem decoded13 : decodeKey 6 [32, 288, 562, 832, 848, 1104, 1106] = some code13 := by
  have hserial : serialCode code13 = [32, 288, 562, 832, 848, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code13 (by decide) (by decide +kernel)

private def code14 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 2, 0, 0, 1, 1].get⟩
private def adj14 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 5, 7], [3, 8, 9], [3, 8, 9], [2, 7], [3, 6], [4, 5], [4, 5]]
private def witness14 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 2)], #v[(2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 2)], #v[(1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (5, 2)], #v[(4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (2, 3), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (4, 2)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 2)], #v[(6, 2), (6, 2), (5, 2), (2, 2), (1, 1), (1, 1), (4, 2), (3, 2), (0, 1), (2, 2)], #v[(6, 2), (6, 2), (5, 2), (2, 2), (1, 1), (1, 1), (4, 2), (3, 2), (2, 2), (0, 1)]]
private def scaled14 : Vector Nat 10 := #v[0, 0, 90, 122, 39, 39, 108, 120, 2, 2]
private def vertices14 : Vector code14.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code14.extra 6))⟩]
private def edges14 : List (code14.Vertex × code14.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code14.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code14.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw14 : bfsCheck 10 (adjData adj14) (witnessData witness14) = true :=
  Eq.refl true
private theorem scoresRaw14 : scoresCheck 10 6 (witnessData witness14) scaled14.toList = true :=
  Eq.refl true
private theorem marginRaw14 : marginCheck 10 (adjData adj14) scaled14.toList = true :=
  Eq.refl true
private theorem increasingRaw14 : increasing (vertices14.toList.map (vertexKey code14)) = true :=
  Eq.refl true
private theorem edgesRaw14 : ((orderedEdges code14) == edges14) = true :=
  Eq.refl true
private theorem adjRaw14 :
    ((predecessorsFrom code14 vertices14 edges14).toList == adj14.toList) = true :=
  Eq.refl true

private theorem adjChecked14 :
    (letI := codeOrder code14; indexedPredecessors code14.graph) = adj14 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code14 vertices14 increasingRaw14,
    beq_iff_eq.mp edgesRaw14]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw14)

private theorem strict14 :
    4 * codeD code14 < (Fintype.card code14.Vertex - 6) * codeC code14 :=
  MostafaFinal.strict_of_compact code14 adj14 witness14 scaled14 6
    adjChecked14.symm bfsRaw14 scoresRaw14 marginRaw14

private theorem decoded14 : decodeKey 6 [32, 288, 562, 832, 848, 1105, 1105] = some code14 := by
  have hserial : serialCode code14 = [32, 288, 562, 832, 848, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code14 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 288, 561, 832, 848, 1105, 1106],
  [32, 288, 561, 832, 849, 1104, 1106],
  [32, 288, 561, 832, 849, 1105, 1105],
  [32, 288, 562, 832, 848, 1104, 1106],
  [32, 288, 562, 832, 848, 1105, 1105]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code10, code11, code12, code13, code14] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded10, decoded11, decoded12, decoded13, decoded14]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict10
  · exact strict11
  · exact strict12
  · exact strict13
  · exact strict14

end ScoreK6From0010To0015
