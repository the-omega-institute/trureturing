/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0005To0010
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

namespace ScoreK6From0005To0010

private def code5 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 2, 0, 2].get⟩
private def adj5 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 4, 6], [3, 5, 8], [4, 7, 9], [3, 7], [5, 6], [4, 9], [5, 8]]
private def witness5 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled5 : Vector Nat 10 := #v[0, 0, 30, 40, 28, 13, 8, 4, 5, 2]
private def vertices5 : Vector code5.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code5.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code5.extra 6))⟩]
private def edges5 : List (code5.Vertex × code5.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code5.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code5.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code5.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code5.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw5 : bfsCheck 10 (adjData adj5) (witnessData witness5) = true :=
  Eq.refl true
private theorem scoresRaw5 : scoresCheck 10 2 (witnessData witness5) scaled5.toList = true :=
  Eq.refl true
private theorem marginRaw5 : marginCheck 10 (adjData adj5) scaled5.toList = true :=
  Eq.refl true
private theorem increasingRaw5 : increasing (vertices5.toList.map (vertexKey code5)) = true :=
  Eq.refl true
private theorem edgesRaw5 : ((orderedEdges code5) == edges5) = true :=
  Eq.refl true
private theorem adjRaw5 :
    ((predecessorsFrom code5 vertices5 edges5).toList == adj5.toList) = true :=
  Eq.refl true

private theorem adjChecked5 :
    (letI := codeOrder code5; indexedPredecessors code5.graph) = adj5 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code5 vertices5 increasingRaw5,
    beq_iff_eq.mp edgesRaw5]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw5)

private theorem strict5 :
    4 * codeD code5 < (Fintype.card code5.Vertex - 6) * codeC code5 :=
  MostafaFinal.strict_of_compact code5 adj5 witness5 scaled5 2
    adjChecked5.symm bfsRaw5 scoresRaw5 marginRaw5

private theorem decoded5 : decodeKey 6 [32, 288, 560, 832, 850, 1104, 1106] = some code5 := by
  have hserial : serialCode code5 = [32, 288, 560, 832, 850, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code5 (by decide) (by decide +kernel)

private def code6 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 2, 1, 1].get⟩
private def adj6 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 4, 6], [3, 8, 9], [7, 8, 9], [3, 7], [5, 6], [4, 5], [4, 5]]
private def witness6 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 3), (1, 1), (1, 1)], #v[(5, 3), (5, 3), (4, 3), (3, 3), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]
private def scaled6 : Vector Nat 10 := #v[0, 0, 90, 122, 73, 25, 34, 20, 13, 13]
private def vertices6 : Vector code6.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code6.extra 6))⟩]
private def edges6 : List (code6.Vertex × code6.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code6.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code6.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code6.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw6 : bfsCheck 10 (adjData adj6) (witnessData witness6) = true :=
  Eq.refl true
private theorem scoresRaw6 : scoresCheck 10 6 (witnessData witness6) scaled6.toList = true :=
  Eq.refl true
private theorem marginRaw6 : marginCheck 10 (adjData adj6) scaled6.toList = true :=
  Eq.refl true
private theorem increasingRaw6 : increasing (vertices6.toList.map (vertexKey code6)) = true :=
  Eq.refl true
private theorem edgesRaw6 : ((orderedEdges code6) == edges6) = true :=
  Eq.refl true
private theorem adjRaw6 :
    ((predecessorsFrom code6 vertices6 edges6).toList == adj6.toList) = true :=
  Eq.refl true

private theorem adjChecked6 :
    (letI := codeOrder code6; indexedPredecessors code6.graph) = adj6 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code6 vertices6 increasingRaw6,
    beq_iff_eq.mp edgesRaw6]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw6)

private theorem strict6 :
    4 * codeD code6 < (Fintype.card code6.Vertex - 6) * codeC code6 :=
  MostafaFinal.strict_of_compact code6 adj6 witness6 scaled6 6
    adjChecked6.symm bfsRaw6 scoresRaw6 marginRaw6

private theorem decoded6 : decodeKey 6 [32, 288, 560, 832, 850, 1105, 1105] = some code6 := by
  have hserial : serialCode code6 = [32, 288, 560, 832, 850, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code6 (by decide) (by decide +kernel)

private def code7 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 1, 1, 0, 2].get⟩
private def adj7 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 6, 7], [5, 6, 8], [4, 7, 9], [3, 4], [3, 5], [4, 9], [5, 8]]
private def witness7 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled7 : Vector Nat 10 := #v[0, 0, 30, 38, 16, 16, 16, 16, 2, 2]
private def vertices7 : Vector code7.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code7.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code7.extra 6))⟩]
private def edges7 : List (code7.Vertex × code7.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code7.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code7.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code7.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code7.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw7 : bfsCheck 10 (adjData adj7) (witnessData witness7) = true :=
  Eq.refl true
private theorem scoresRaw7 : scoresCheck 10 2 (witnessData witness7) scaled7.toList = true :=
  Eq.refl true
private theorem marginRaw7 : marginCheck 10 (adjData adj7) scaled7.toList = true :=
  Eq.refl true
private theorem increasingRaw7 : increasing (vertices7.toList.map (vertexKey code7)) = true :=
  Eq.refl true
private theorem edgesRaw7 : ((orderedEdges code7) == edges7) = true :=
  Eq.refl true
private theorem adjRaw7 :
    ((predecessorsFrom code7 vertices7 edges7).toList == adj7.toList) = true :=
  Eq.refl true

private theorem adjChecked7 :
    (letI := codeOrder code7; indexedPredecessors code7.graph) = adj7 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code7 vertices7 increasingRaw7,
    beq_iff_eq.mp edgesRaw7]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw7)

private theorem strict7 :
    4 * codeD code7 < (Fintype.card code7.Vertex - 6) * codeC code7 :=
  MostafaFinal.strict_of_compact code7 adj7 witness7 scaled7 2
    adjChecked7.symm bfsRaw7 scoresRaw7 marginRaw7

private theorem decoded7 : decodeKey 6 [32, 288, 560, 833, 849, 1104, 1106] = some code7 := by
  have hserial : serialCode code7 = [32, 288, 560, 833, 849, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code7 (by decide) (by decide +kernel)

private def code8 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 1, 1, 1, 1].get⟩
private def adj8 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 6, 7], [6, 8, 9], [7, 8, 9], [3, 4], [3, 5], [4, 5], [4, 5]]
private def witness8 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 2), (5, 2)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 2), (5, 2)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2), (1, 1), (3, 3), (1, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1), (3, 3), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (3, 3), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled8 : Vector Nat 10 := #v[0, 0, 90, 118, 43, 43, 50, 50, 7, 7]
private def vertices8 : Vector code8.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code8.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code8.extra 6))⟩]
private def edges8 : List (code8.Vertex × code8.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code8.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code8.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code8.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code8.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw8 : bfsCheck 10 (adjData adj8) (witnessData witness8) = true :=
  Eq.refl true
private theorem scoresRaw8 : scoresCheck 10 6 (witnessData witness8) scaled8.toList = true :=
  Eq.refl true
private theorem marginRaw8 : marginCheck 10 (adjData adj8) scaled8.toList = true :=
  Eq.refl true
private theorem increasingRaw8 : increasing (vertices8.toList.map (vertexKey code8)) = true :=
  Eq.refl true
private theorem edgesRaw8 : ((orderedEdges code8) == edges8) = true :=
  Eq.refl true
private theorem adjRaw8 :
    ((predecessorsFrom code8 vertices8 edges8).toList == adj8.toList) = true :=
  Eq.refl true

private theorem adjChecked8 :
    (letI := codeOrder code8; indexedPredecessors code8.graph) = adj8 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code8 vertices8 increasingRaw8,
    beq_iff_eq.mp edgesRaw8]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw8)

private theorem strict8 :
    4 * codeD code8 < (Fintype.card code8.Vertex - 6) * codeC code8 :=
  MostafaFinal.strict_of_compact code8 adj8 witness8 scaled8 6
    adjChecked8.symm bfsRaw8 scoresRaw8 marginRaw8

private theorem decoded8 : decodeKey 6 [32, 288, 560, 833, 849, 1105, 1105] = some code8 := by
  have hserial : serialCode code8 = [32, 288, 560, 833, 849, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code8 (by decide) (by decide +kernel)

private def code9 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 0, 0, 3].get⟩
private def adj9 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 5, 6], [3, 5, 7], [3, 4, 9], [2, 3], [4, 8], [7, 9], [5, 8]]
private def witness9 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (6, 2), (5, 2), (3, 2), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled9 : Vector Nat 10 := #v[0, 0, 30, 40, 17, 17, 36, 7, 2, 7]
private def vertices9 : Vector code9.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code9.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code9.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code9.extra 6))⟩]
private def edges9 : List (code9.Vertex × code9.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code9.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code9.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code9.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code9.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code9.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code9.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw9 : bfsCheck 10 (adjData adj9) (witnessData witness9) = true :=
  Eq.refl true
private theorem scoresRaw9 : scoresCheck 10 2 (witnessData witness9) scaled9.toList = true :=
  Eq.refl true
private theorem marginRaw9 : marginCheck 10 (adjData adj9) scaled9.toList = true :=
  Eq.refl true
private theorem increasingRaw9 : increasing (vertices9.toList.map (vertexKey code9)) = true :=
  Eq.refl true
private theorem edgesRaw9 : ((orderedEdges code9) == edges9) = true :=
  Eq.refl true
private theorem adjRaw9 :
    ((predecessorsFrom code9 vertices9 edges9).toList == adj9.toList) = true :=
  Eq.refl true

private theorem adjChecked9 :
    (letI := codeOrder code9; indexedPredecessors code9.graph) = adj9 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code9 vertices9 increasingRaw9,
    beq_iff_eq.mp edgesRaw9]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw9)

private theorem strict9 :
    4 * codeD code9 < (Fintype.card code9.Vertex - 6) * codeC code9 :=
  MostafaFinal.strict_of_compact code9 adj9 witness9 scaled9 2
    adjChecked9.symm bfsRaw9 scoresRaw9 marginRaw9

private theorem decoded9 : decodeKey 6 [32, 288, 561, 832, 848, 1104, 1107] = some code9 := by
  have hserial : serialCode code9 = [32, 288, 561, 832, 848, 1104, 1107] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code9 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 288, 560, 832, 850, 1104, 1106],
  [32, 288, 560, 832, 850, 1105, 1105],
  [32, 288, 560, 833, 849, 1104, 1106],
  [32, 288, 560, 833, 849, 1105, 1105],
  [32, 288, 561, 832, 848, 1104, 1107]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code5, code6, code7, code8, code9] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded5, decoded6, decoded7, decoded8, decoded9]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict5
  · exact strict6
  · exact strict7
  · exact strict8
  · exact strict9

end ScoreK6From0005To0010
