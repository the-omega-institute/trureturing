/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0095To0100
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

namespace ScoreK4From0095To0100

private def code95 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 0, 3].get⟩
private def adj95 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 9, 11], [2, 7], [6, 8], [4, 7], [5, 10], [9, 11], [5, 10]]
private def witness95 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled95 : Vector Nat 12 := #v[0, 20, 58, 36, 64, 49, 8, 2, 10, 9, 1, 9]
private def vertices95 : Vector code95.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code95.extra 4))⟩]
private def edges95 : List (code95.Vertex × code95.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code95.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code95.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code95.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code95.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code95.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code95.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code95.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw95 : bfsCheck 12 (adjData adj95) (witnessData witness95) = true :=
  Eq.refl true
private theorem scoresRaw95 : scoresCheck 12 2 (witnessData witness95) scaled95.toList = true :=
  Eq.refl true
private theorem marginRaw95 : marginCheck 12 (adjData adj95) scaled95.toList = true :=
  Eq.refl true
private theorem increasingRaw95 : increasing (vertices95.toList.map (vertexKey code95)) = true :=
  Eq.refl true
private theorem edgesRaw95 : ((orderedEdges code95) == edges95) = true :=
  Eq.refl true
private theorem adjRaw95 :
    ((predecessorsFrom code95 vertices95 edges95).toList == adj95.toList) = true :=
  Eq.refl true

private theorem adjChecked95 :
    (letI := codeOrder code95; indexedPredecessors code95.graph) = adj95 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code95 vertices95 increasingRaw95,
    beq_iff_eq.mp edgesRaw95]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw95)

private theorem strict95 :
    4 * codeD code95 < (Fintype.card code95.Vertex - 6) * codeC code95 :=
  MostafaFinal.strict_of_compact code95 adj95 witness95 scaled95 2
    adjChecked95.symm bfsRaw95 scoresRaw95 marginRaw95

private theorem decoded95 : decodeKey 4 [18, 288, 291, 560, 819] = some code95 := by
  have hserial : serialCode code95 = [18, 288, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code95 (by decide) (by decide +kernel)

private def code96 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 0, 4].get⟩
private def adj96 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 7], [2, 4], [4, 8, 11], [2, 4], [6, 9], [8, 10], [9, 11], [6, 10]]
private def witness96 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled96 : Vector Nat 12 := #v[0, 20, 49, 36, 61, 24, 58, 24, 16, 2, 2, 16]
private def vertices96 : Vector code96.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code96.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code96.extra 4))⟩]
private def edges96 : List (code96.Vertex × code96.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code96.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code96.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code96.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw96 : bfsCheck 12 (adjData adj96) (witnessData witness96) = true :=
  Eq.refl true
private theorem scoresRaw96 : scoresCheck 12 2 (witnessData witness96) scaled96.toList = true :=
  Eq.refl true
private theorem marginRaw96 : marginCheck 12 (adjData adj96) scaled96.toList = true :=
  Eq.refl true
private theorem increasingRaw96 : increasing (vertices96.toList.map (vertexKey code96)) = true :=
  Eq.refl true
private theorem edgesRaw96 : ((orderedEdges code96) == edges96) = true :=
  Eq.refl true
private theorem adjRaw96 :
    ((predecessorsFrom code96 vertices96 edges96).toList == adj96.toList) = true :=
  Eq.refl true

private theorem adjChecked96 :
    (letI := codeOrder code96; indexedPredecessors code96.graph) = adj96 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code96 vertices96 increasingRaw96,
    beq_iff_eq.mp edgesRaw96]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw96)

private theorem strict96 :
    4 * codeD code96 < (Fintype.card code96.Vertex - 6) * codeC code96 :=
  MostafaFinal.strict_of_compact code96 adj96 witness96 scaled96 2
    adjChecked96.symm bfsRaw96 scoresRaw96 marginRaw96

private theorem decoded96 : decodeKey 4 [18, 289, 289, 560, 820] = some code96 := by
  have hserial : serialCode code96 = [18, 289, 289, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code96 (by decide) (by decide +kernel)

private def code97 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 1, 3].get⟩
private def adj97 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [8, 9, 11], [2, 4], [4, 6], [6, 10], [9, 11], [6, 10]]
private def witness97 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (7, 2), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (6, 4), (7, 4), (4, 2), (5, 2), (2, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled97 : Vector Nat 12 := #v[0, 40, 98, 72, 122, 48, 98, 48, 112, 18, 2, 18]
private def vertices97 : Vector code97.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code97.extra 4))⟩]
private def edges97 : List (code97.Vertex × code97.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code97.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code97.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code97.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code97.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw97 : bfsCheck 12 (adjData adj97) (witnessData witness97) = true :=
  Eq.refl true
private theorem scoresRaw97 : scoresCheck 12 4 (witnessData witness97) scaled97.toList = true :=
  Eq.refl true
private theorem marginRaw97 : marginCheck 12 (adjData adj97) scaled97.toList = true :=
  Eq.refl true
private theorem increasingRaw97 : increasing (vertices97.toList.map (vertexKey code97)) = true :=
  Eq.refl true
private theorem edgesRaw97 : ((orderedEdges code97) == edges97) = true :=
  Eq.refl true
private theorem adjRaw97 :
    ((predecessorsFrom code97 vertices97 edges97).toList == adj97.toList) = true :=
  Eq.refl true

private theorem adjChecked97 :
    (letI := codeOrder code97; indexedPredecessors code97.graph) = adj97 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code97 vertices97 increasingRaw97,
    beq_iff_eq.mp edgesRaw97]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw97)

private theorem strict97 :
    4 * codeD code97 < (Fintype.card code97.Vertex - 6) * codeC code97 :=
  MostafaFinal.strict_of_compact code97 adj97 witness97 scaled97 4
    adjChecked97.symm bfsRaw97 scoresRaw97 marginRaw97

private theorem decoded97 : decodeKey 4 [18, 289, 289, 561, 819] = some code97 := by
  have hserial : serialCode code97 = [18, 289, 289, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code97 (by decide) (by decide +kernel)

private def code98 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 0, 3].get⟩
private def adj98 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 9, 11], [2, 8], [4, 7], [6, 10], [9, 11], [6, 10]]
private def witness98 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (4, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled98 : Vector Nat 12 := #v[0, 20, 50, 36, 58, 40, 49, 8, 10, 9, 1, 9]
private def vertices98 : Vector code98.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code98.extra 4))⟩]
private def edges98 : List (code98.Vertex × code98.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code98.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code98.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code98.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code98.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw98 : bfsCheck 12 (adjData adj98) (witnessData witness98) = true :=
  Eq.refl true
private theorem scoresRaw98 : scoresCheck 12 2 (witnessData witness98) scaled98.toList = true :=
  Eq.refl true
private theorem marginRaw98 : marginCheck 12 (adjData adj98) scaled98.toList = true :=
  Eq.refl true
private theorem increasingRaw98 : increasing (vertices98.toList.map (vertexKey code98)) = true :=
  Eq.refl true
private theorem edgesRaw98 : ((orderedEdges code98) == edges98) = true :=
  Eq.refl true
private theorem adjRaw98 :
    ((predecessorsFrom code98 vertices98 edges98).toList == adj98.toList) = true :=
  Eq.refl true

private theorem adjChecked98 :
    (letI := codeOrder code98; indexedPredecessors code98.graph) = adj98 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code98 vertices98 increasingRaw98,
    beq_iff_eq.mp edgesRaw98]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw98)

private theorem strict98 :
    4 * codeD code98 < (Fintype.card code98.Vertex - 6) * codeC code98 :=
  MostafaFinal.strict_of_compact code98 adj98 witness98 scaled98 2
    adjChecked98.symm bfsRaw98 scoresRaw98 marginRaw98

private theorem decoded98 : decodeKey 4 [18, 289, 290, 560, 819] = some code98 := by
  have hserial : serialCode code98 = [18, 289, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code98 (by decide) (by decide +kernel)

private def code99 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 1, 0, 4].get⟩
private def adj99 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 7], [4, 8, 11], [2, 3], [2, 4], [5, 9], [8, 10], [9, 11], [5, 10]]
private def witness99 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled99 : Vector Nat 12 := #v[0, 10, 28, 18, 30, 29, 24, 0, 8, 1, 1, 8]
private def vertices99 : Vector code99.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code99.extra 4))⟩]
private def edges99 : List (code99.Vertex × code99.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code99.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code99.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw99 : bfsCheck 12 (adjData adj99) (witnessData witness99) = true :=
  Eq.refl true
private theorem scoresRaw99 : scoresCheck 12 1 (witnessData witness99) scaled99.toList = true :=
  Eq.refl true
private theorem marginRaw99 : marginCheck 12 (adjData adj99) scaled99.toList = true :=
  Eq.refl true
private theorem increasingRaw99 : increasing (vertices99.toList.map (vertexKey code99)) = true :=
  Eq.refl true
private theorem edgesRaw99 : ((orderedEdges code99) == edges99) = true :=
  Eq.refl true
private theorem adjRaw99 :
    ((predecessorsFrom code99 vertices99 edges99).toList == adj99.toList) = true :=
  Eq.refl true

private theorem adjChecked99 :
    (letI := codeOrder code99; indexedPredecessors code99.graph) = adj99 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code99 vertices99 increasingRaw99,
    beq_iff_eq.mp edgesRaw99]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw99)

private theorem strict99 :
    4 * codeD code99 < (Fintype.card code99.Vertex - 6) * codeC code99 :=
  MostafaFinal.strict_of_compact code99 adj99 witness99 scaled99 1
    adjChecked99.symm bfsRaw99 scoresRaw99 marginRaw99

private theorem decoded99 : decodeKey 4 [19, 288, 289, 560, 820] = some code99 := by
  have hserial : serialCode code99 = [19, 288, 289, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code99 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 288, 291, 560, 819],
  [18, 289, 289, 560, 820],
  [18, 289, 289, 561, 819],
  [18, 289, 290, 560, 819],
  [19, 288, 289, 560, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code95, code96, code97, code98, code99] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded95, decoded96, decoded97, decoded98, decoded99]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict95
  · exact strict96
  · exact strict97
  · exact strict98
  · exact strict99

end ScoreK4From0095To0100
