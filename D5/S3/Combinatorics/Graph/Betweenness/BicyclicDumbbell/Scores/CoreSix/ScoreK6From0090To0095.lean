/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0090To0095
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

namespace ScoreK6From0090To0095

private def code90 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 1, 0, 2, 0].get⟩
private def adj90 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 5, 8], [2, 4, 6], [5, 7, 9], [2, 6], [4, 9], [6, 8]]
private def witness90 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (4, 1), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled90 : Vector Nat 10 := #v[0, 0, 20, 16, 34, 32, 14, 4, 6, 4]
private def vertices90 : Vector code90.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code90.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code90.extra 5))⟩]
private def edges90 : List (code90.Vertex × code90.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code90.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code90.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code90.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code90.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw90 : bfsCheck 10 (adjData adj90) (witnessData witness90) = true :=
  Eq.refl true
private theorem scoresRaw90 : scoresCheck 10 2 (witnessData witness90) scaled90.toList = true :=
  Eq.refl true
private theorem marginRaw90 : marginCheck 10 (adjData adj90) scaled90.toList = true :=
  Eq.refl true
private theorem increasingRaw90 : increasing (vertices90.toList.map (vertexKey code90)) = true :=
  Eq.refl true
private theorem edgesRaw90 : ((orderedEdges code90) == edges90) = true :=
  Eq.refl true
private theorem adjRaw90 :
    ((predecessorsFrom code90 vertices90 edges90).toList == adj90.toList) = true :=
  Eq.refl true

private theorem adjChecked90 :
    (letI := codeOrder code90; indexedPredecessors code90.graph) = adj90 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code90 vertices90 increasingRaw90,
    beq_iff_eq.mp edgesRaw90]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw90)

private theorem strict90 :
    4 * codeD code90 < (Fintype.card code90.Vertex - 6) * codeC code90 :=
  MostafaFinal.strict_of_compact code90 adj90 witness90 scaled90 2
    adjChecked90.symm bfsRaw90 scoresRaw90 marginRaw90

private theorem decoded90 : decodeKey 6 [32, 305, 576, 593, 832, 850, 1104] = some code90 := by
  have hserial : serialCode code90 = [32, 305, 576, 593, 832, 850, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code90 (by decide) (by decide +kernel)

private def code91 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 1, 1, 0, 1].get⟩
private def adj91 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 6, 8], [2, 8, 9], [4, 7, 9], [2, 6], [4, 5], [5, 6]]
private def witness91 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]
private def scaled91 : Vector Nat 10 := #v[0, 0, 19, 16, 31, 17, 21, 10, 12, 2]
private def vertices91 : Vector code91.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code91.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code91.extra 6))⟩]
private def edges91 : List (code91.Vertex × code91.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code91.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code91.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code91.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code91.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw91 : bfsCheck 10 (adjData adj91) (witnessData witness91) = true :=
  Eq.refl true
private theorem scoresRaw91 : scoresCheck 10 2 (witnessData witness91) scaled91.toList = true :=
  Eq.refl true
private theorem marginRaw91 : marginCheck 10 (adjData adj91) scaled91.toList = true :=
  Eq.refl true
private theorem increasingRaw91 : increasing (vertices91.toList.map (vertexKey code91)) = true :=
  Eq.refl true
private theorem edgesRaw91 : ((orderedEdges code91) == edges91) = true :=
  Eq.refl true
private theorem adjRaw91 :
    ((predecessorsFrom code91 vertices91 edges91).toList == adj91.toList) = true :=
  Eq.refl true

private theorem adjChecked91 :
    (letI := codeOrder code91; indexedPredecessors code91.graph) = adj91 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code91 vertices91 increasingRaw91,
    beq_iff_eq.mp edgesRaw91]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw91)

private theorem strict91 :
    4 * codeD code91 < (Fintype.card code91.Vertex - 6) * codeC code91 :=
  MostafaFinal.strict_of_compact code91 adj91 witness91 scaled91 2
    adjChecked91.symm bfsRaw91 scoresRaw91 marginRaw91

private theorem decoded91 : decodeKey 6 [32, 305, 576, 593, 833, 848, 1105] = some code91 := by
  have hserial : serialCode code91 = [32, 305, 576, 593, 833, 848, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code91 (by decide) (by decide +kernel)

private def code92 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 1, 1, 1, 0].get⟩
private def adj92 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 8, 9], [2, 6, 8], [5, 7, 9], [2, 6], [4, 5], [4, 6]]
private def witness92 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (4, 1), (5, 1), (3, 1), (3, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (2, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]
private def scaled92 : Vector Nat 10 := #v[0, 0, 18, 16, 30, 24, 16, 4, 18, 12]
private def vertices92 : Vector code92.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code92.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩]
private def edges92 : List (code92.Vertex × code92.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code92.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code92.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw92 : bfsCheck 10 (adjData adj92) (witnessData witness92) = true :=
  Eq.refl true
private theorem scoresRaw92 : scoresCheck 10 2 (witnessData witness92) scaled92.toList = true :=
  Eq.refl true
private theorem marginRaw92 : marginCheck 10 (adjData adj92) scaled92.toList = true :=
  Eq.refl true
private theorem increasingRaw92 : increasing (vertices92.toList.map (vertexKey code92)) = true :=
  Eq.refl true
private theorem edgesRaw92 : ((orderedEdges code92) == edges92) = true :=
  Eq.refl true
private theorem adjRaw92 :
    ((predecessorsFrom code92 vertices92 edges92).toList == adj92.toList) = true :=
  Eq.refl true

private theorem adjChecked92 :
    (letI := codeOrder code92; indexedPredecessors code92.graph) = adj92 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code92 vertices92 increasingRaw92,
    beq_iff_eq.mp edgesRaw92]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw92)

private theorem strict92 :
    4 * codeD code92 < (Fintype.card code92.Vertex - 6) * codeC code92 :=
  MostafaFinal.strict_of_compact code92 adj92 witness92 scaled92 2
    adjChecked92.symm bfsRaw92 scoresRaw92 marginRaw92

private theorem decoded92 : decodeKey 6 [32, 305, 576, 593, 833, 849, 1104] = some code92 := by
  have hserial : serialCode code92 = [32, 305, 576, 593, 833, 849, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code92 (by decide) (by decide +kernel)

private def code93 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 1, 2, 0, 0].get⟩
private def adj93 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 6, 8], [2, 6, 9], [4, 5, 7], [2, 6], [4, 9], [5, 8]]
private def witness93 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (3, 2), (2, 1), (4, 1), (3, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (2, 1), (1, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (3, 2)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1)]]
private def scaled93 : Vector Nat 10 := #v[0, 0, 18, 16, 32, 20, 28, 8, 6, 6]
private def vertices93 : Vector code93.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code93.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩]
private def edges93 : List (code93.Vertex × code93.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code93.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code93.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw93 : bfsCheck 10 (adjData adj93) (witnessData witness93) = true :=
  Eq.refl true
private theorem scoresRaw93 : scoresCheck 10 2 (witnessData witness93) scaled93.toList = true :=
  Eq.refl true
private theorem marginRaw93 : marginCheck 10 (adjData adj93) scaled93.toList = true :=
  Eq.refl true
private theorem increasingRaw93 : increasing (vertices93.toList.map (vertexKey code93)) = true :=
  Eq.refl true
private theorem edgesRaw93 : ((orderedEdges code93) == edges93) = true :=
  Eq.refl true
private theorem adjRaw93 :
    ((predecessorsFrom code93 vertices93 edges93).toList == adj93.toList) = true :=
  Eq.refl true

private theorem adjChecked93 :
    (letI := codeOrder code93; indexedPredecessors code93.graph) = adj93 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code93 vertices93 increasingRaw93,
    beq_iff_eq.mp edgesRaw93]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw93)

private theorem strict93 :
    4 * codeD code93 < (Fintype.card code93.Vertex - 6) * codeC code93 :=
  MostafaFinal.strict_of_compact code93 adj93 witness93 scaled93 2
    adjChecked93.symm bfsRaw93 scoresRaw93 marginRaw93

private theorem decoded93 : decodeKey 6 [32, 305, 576, 593, 834, 848, 1104] = some code93 := by
  have hserial : serialCode code93 = [32, 305, 576, 593, 834, 848, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code93 (by decide) (by decide +kernel)

private def code94 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 2, 0, 0, 1].get⟩
private def adj94 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 5, 6], [2, 4, 9], [4, 8, 9], [2, 8], [6, 7], [5, 6]]
private def witness94 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 2)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 3), (1, 1)], #v[(4, 3), (3, 1), (3, 3), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (2, 2), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled94 : Vector Nat 10 := #v[0, 0, 68, 48, 93, 77, 49, 18, 22, 9]
private def vertices94 : Vector code94.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code94.extra 6))⟩]
private def edges94 : List (code94.Vertex × code94.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code94.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code94.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code94.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw94 : bfsCheck 10 (adjData adj94) (witnessData witness94) = true :=
  Eq.refl true
private theorem scoresRaw94 : scoresCheck 10 6 (witnessData witness94) scaled94.toList = true :=
  Eq.refl true
private theorem marginRaw94 : marginCheck 10 (adjData adj94) scaled94.toList = true :=
  Eq.refl true
private theorem increasingRaw94 : increasing (vertices94.toList.map (vertexKey code94)) = true :=
  Eq.refl true
private theorem edgesRaw94 : ((orderedEdges code94) == edges94) = true :=
  Eq.refl true
private theorem adjRaw94 :
    ((predecessorsFrom code94 vertices94 edges94).toList == adj94.toList) = true :=
  Eq.refl true

private theorem adjChecked94 :
    (letI := codeOrder code94; indexedPredecessors code94.graph) = adj94 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code94 vertices94 increasingRaw94,
    beq_iff_eq.mp edgesRaw94]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw94)

private theorem strict94 :
    4 * codeD code94 < (Fintype.card code94.Vertex - 6) * codeC code94 :=
  MostafaFinal.strict_of_compact code94 adj94 witness94 scaled94 6
    adjChecked94.symm bfsRaw94 scoresRaw94 marginRaw94

private theorem decoded94 : decodeKey 6 [32, 305, 576, 594, 832, 848, 1105] = some code94 := by
  have hserial : serialCode code94 = [32, 305, 576, 594, 832, 848, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code94 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 305, 576, 593, 832, 850, 1104],
  [32, 305, 576, 593, 833, 848, 1105],
  [32, 305, 576, 593, 833, 849, 1104],
  [32, 305, 576, 593, 834, 848, 1104],
  [32, 305, 576, 594, 832, 848, 1105]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code90, code91, code92, code93, code94] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded90, decoded91, decoded92, decoded93, decoded94]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict90
  · exact strict91
  · exact strict92
  · exact strict93
  · exact strict94

end ScoreK6From0090To0095
