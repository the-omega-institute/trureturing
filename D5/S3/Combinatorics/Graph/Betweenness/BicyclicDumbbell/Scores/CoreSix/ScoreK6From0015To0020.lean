/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0015To0020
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

namespace ScoreK6From0015To0020

private def code15 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 0, 0, 3].get⟩
private def adj15 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2], [2, 5, 6], [4, 6, 7], [4, 5, 9], [5, 8], [7, 9], [6, 8]]
private def witness15 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled15 : Vector Nat 10 := #v[0, 0, 40, 16, 40, 17, 17, 7, 2, 7]
private def vertices15 : Vector code15.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code15.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code15.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code15.extra 6))⟩]
private def edges15 : List (code15.Vertex × code15.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code15.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code15.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code15.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code15.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code15.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code15.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw15 : bfsCheck 10 (adjData adj15) (witnessData witness15) = true :=
  Eq.refl true
private theorem scoresRaw15 : scoresCheck 10 2 (witnessData witness15) scaled15.toList = true :=
  Eq.refl true
private theorem marginRaw15 : marginCheck 10 (adjData adj15) scaled15.toList = true :=
  Eq.refl true
private theorem increasingRaw15 : increasing (vertices15.toList.map (vertexKey code15)) = true :=
  Eq.refl true
private theorem edgesRaw15 : ((orderedEdges code15) == edges15) = true :=
  Eq.refl true
private theorem adjRaw15 :
    ((predecessorsFrom code15 vertices15 edges15).toList == adj15.toList) = true :=
  Eq.refl true

private theorem adjChecked15 :
    (letI := codeOrder code15; indexedPredecessors code15.graph) = adj15 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code15 vertices15 increasingRaw15,
    beq_iff_eq.mp edgesRaw15]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw15)

private theorem strict15 :
    4 * codeD code15 < (Fintype.card code15.Vertex - 6) * codeC code15 :=
  MostafaFinal.strict_of_compact code15 adj15 witness15 scaled15 2
    adjChecked15.symm bfsRaw15 scoresRaw15 marginRaw15

private theorem decoded15 : decodeKey 6 [32, 289, 560, 832, 848, 1104, 1107] = some code15 := by
  have hserial : serialCode code15 = [32, 289, 560, 832, 848, 1104, 1107] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code15 (by decide) (by decide +kernel)

private def code16 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 0, 1, 2].get⟩
private def adj16 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2], [2, 5, 6], [4, 7, 8], [4, 7, 9], [5, 6], [5, 9], [6, 8]]
private def witness16 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled16 : Vector Nat 10 := #v[0, 0, 40, 16, 41, 17, 17, 1, 2, 2]
private def vertices16 : Vector code16.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code16.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code16.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code16.extra 6))⟩]
private def edges16 : List (code16.Vertex × code16.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code16.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code16.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code16.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code16.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code16.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code16.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw16 : bfsCheck 10 (adjData adj16) (witnessData witness16) = true :=
  Eq.refl true
private theorem scoresRaw16 : scoresCheck 10 2 (witnessData witness16) scaled16.toList = true :=
  Eq.refl true
private theorem marginRaw16 : marginCheck 10 (adjData adj16) scaled16.toList = true :=
  Eq.refl true
private theorem increasingRaw16 : increasing (vertices16.toList.map (vertexKey code16)) = true :=
  Eq.refl true
private theorem edgesRaw16 : ((orderedEdges code16) == edges16) = true :=
  Eq.refl true
private theorem adjRaw16 :
    ((predecessorsFrom code16 vertices16 edges16).toList == adj16.toList) = true :=
  Eq.refl true

private theorem adjChecked16 :
    (letI := codeOrder code16; indexedPredecessors code16.graph) = adj16 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code16 vertices16 increasingRaw16,
    beq_iff_eq.mp edgesRaw16]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw16)

private theorem strict16 :
    4 * codeD code16 < (Fintype.card code16.Vertex - 6) * codeC code16 :=
  MostafaFinal.strict_of_compact code16 adj16 witness16 scaled16 2
    adjChecked16.symm bfsRaw16 scoresRaw16 marginRaw16

private theorem decoded16 : decodeKey 6 [32, 289, 560, 832, 848, 1105, 1106] = some code16 := by
  have hserial : serialCode code16 = [32, 289, 560, 832, 848, 1105, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code16 (by decide) (by decide +kernel)

private def code17 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 1, 0, 2].get⟩
private def adj17 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2], [2, 5, 7], [4, 6, 8], [5, 7, 9], [4, 6], [5, 9], [6, 8]]
private def witness17 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 3)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (2, 2), (3, 3), (0, 1), (1, 1)], #v[(5, 3), (6, 3), (4, 3), (5, 3), (3, 3), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled17 : Vector Nat 10 := #v[0, 0, 120, 48, 125, 72, 36, 25, 13, 5]
private def vertices17 : Vector code17.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code17.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code17.extra 6))⟩]
private def edges17 : List (code17.Vertex × code17.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code17.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code17.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code17.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code17.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw17 : bfsCheck 10 (adjData adj17) (witnessData witness17) = true :=
  Eq.refl true
private theorem scoresRaw17 : scoresCheck 10 6 (witnessData witness17) scaled17.toList = true :=
  Eq.refl true
private theorem marginRaw17 : marginCheck 10 (adjData adj17) scaled17.toList = true :=
  Eq.refl true
private theorem increasingRaw17 : increasing (vertices17.toList.map (vertexKey code17)) = true :=
  Eq.refl true
private theorem edgesRaw17 : ((orderedEdges code17) == edges17) = true :=
  Eq.refl true
private theorem adjRaw17 :
    ((predecessorsFrom code17 vertices17 edges17).toList == adj17.toList) = true :=
  Eq.refl true

private theorem adjChecked17 :
    (letI := codeOrder code17; indexedPredecessors code17.graph) = adj17 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code17 vertices17 increasingRaw17,
    beq_iff_eq.mp edgesRaw17]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw17)

private theorem strict17 :
    4 * codeD code17 < (Fintype.card code17.Vertex - 6) * codeC code17 :=
  MostafaFinal.strict_of_compact code17 adj17 witness17 scaled17 6
    adjChecked17.symm bfsRaw17 scoresRaw17 marginRaw17

private theorem decoded17 : decodeKey 6 [32, 289, 560, 832, 849, 1104, 1106] = some code17 := by
  have hserial : serialCode code17 = [32, 289, 560, 832, 849, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code17 (by decide) (by decide +kernel)

private def code18 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 1, 1, 1].get⟩
private def adj18 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2], [2, 5, 7], [4, 8, 9], [7, 8, 9], [4, 6], [5, 6], [5, 6]]
private def witness18 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled18 : Vector Nat 10 := #v[0, 0, 40, 16, 42, 21, 5, 10, 1, 1]
private def vertices18 : Vector code18.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code18.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code18.extra 6))⟩]
private def edges18 : List (code18.Vertex × code18.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code18.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code18.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code18.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code18.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw18 : bfsCheck 10 (adjData adj18) (witnessData witness18) = true :=
  Eq.refl true
private theorem scoresRaw18 : scoresCheck 10 2 (witnessData witness18) scaled18.toList = true :=
  Eq.refl true
private theorem marginRaw18 : marginCheck 10 (adjData adj18) scaled18.toList = true :=
  Eq.refl true
private theorem increasingRaw18 : increasing (vertices18.toList.map (vertexKey code18)) = true :=
  Eq.refl true
private theorem edgesRaw18 : ((orderedEdges code18) == edges18) = true :=
  Eq.refl true
private theorem adjRaw18 :
    ((predecessorsFrom code18 vertices18 edges18).toList == adj18.toList) = true :=
  Eq.refl true

private theorem adjChecked18 :
    (letI := codeOrder code18; indexedPredecessors code18.graph) = adj18 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code18 vertices18 increasingRaw18,
    beq_iff_eq.mp edgesRaw18]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw18)

private theorem strict18 :
    4 * codeD code18 < (Fintype.card code18.Vertex - 6) * codeC code18 :=
  MostafaFinal.strict_of_compact code18 adj18 witness18 scaled18 2
    adjChecked18.symm bfsRaw18 scoresRaw18 marginRaw18

private theorem decoded18 : decodeKey 6 [32, 289, 560, 832, 849, 1105, 1105] = some code18 := by
  have hserial : serialCode code18 = [32, 289, 560, 832, 849, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code18 (by decide) (by decide +kernel)

private def code19 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 1, 0, 0, 0, 2].get⟩
private def adj19 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 7], [1, 2], [5, 6, 7], [4, 6, 8], [4, 5, 9], [2, 4], [5, 9], [6, 8]]
private def witness19 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (3, 1), (6, 1), (6, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1)], #v[(5, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (6, 1), (4, 1), (5, 1), (2, 1), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1)]]
private def scaled19 : Vector Nat 10 := #v[0, 0, 40, 16, 40, 13, 13, 40, 1, 1]
private def vertices19 : Vector code19.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code19.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code19.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code19.extra 6))⟩]
private def edges19 : List (code19.Vertex × code19.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code19.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code19.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code19.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code19.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code19.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code19.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw19 : bfsCheck 10 (adjData adj19) (witnessData witness19) = true :=
  Eq.refl true
private theorem scoresRaw19 : scoresCheck 10 2 (witnessData witness19) scaled19.toList = true :=
  Eq.refl true
private theorem marginRaw19 : marginCheck 10 (adjData adj19) scaled19.toList = true :=
  Eq.refl true
private theorem increasingRaw19 : increasing (vertices19.toList.map (vertexKey code19)) = true :=
  Eq.refl true
private theorem edgesRaw19 : ((orderedEdges code19) == edges19) = true :=
  Eq.refl true
private theorem adjRaw19 :
    ((predecessorsFrom code19 vertices19 edges19).toList == adj19.toList) = true :=
  Eq.refl true

private theorem adjChecked19 :
    (letI := codeOrder code19; indexedPredecessors code19.graph) = adj19 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code19 vertices19 increasingRaw19,
    beq_iff_eq.mp edgesRaw19]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw19)

private theorem strict19 :
    4 * codeD code19 < (Fintype.card code19.Vertex - 6) * codeC code19 :=
  MostafaFinal.strict_of_compact code19 adj19 witness19 scaled19 2
    adjChecked19.symm bfsRaw19 scoresRaw19 marginRaw19

private theorem decoded19 : decodeKey 6 [32, 289, 561, 832, 848, 1104, 1106] = some code19 := by
  have hserial : serialCode code19 = [32, 289, 561, 832, 848, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code19 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 289, 560, 832, 848, 1104, 1107],
  [32, 289, 560, 832, 848, 1105, 1106],
  [32, 289, 560, 832, 849, 1104, 1106],
  [32, 289, 560, 832, 849, 1105, 1105],
  [32, 289, 561, 832, 848, 1104, 1106]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code15, code16, code17, code18, code19] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded15, decoded16, decoded17, decoded18, decoded19]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict15
  · exact strict16
  · exact strict17
  · exact strict18
  · exact strict19

end ScoreK6From0015To0020
