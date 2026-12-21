/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0075To0080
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

namespace ScoreK4From0075To0080

private def code75 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 2, 4].get⟩
private def adj75 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [7, 8, 11], [2, 3], [3, 7], [4, 6], [4, 9], [8, 10], [9, 11], [4, 10]]
private def witness75 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled75 : Vector Nat 12 := #v[0, 10, 18, 28, 29, 0, 30, 30, 8, 1, 1, 8]
private def vertices75 : Vector code75.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code75.extra 4))⟩]
private def edges75 : List (code75.Vertex × code75.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw75 : bfsCheck 12 (adjData adj75) (witnessData witness75) = true :=
  Eq.refl true
private theorem scoresRaw75 : scoresCheck 12 1 (witnessData witness75) scaled75.toList = true :=
  Eq.refl true
private theorem marginRaw75 : marginCheck 12 (adjData adj75) scaled75.toList = true :=
  Eq.refl true
private theorem increasingRaw75 : increasing (vertices75.toList.map (vertexKey code75)) = true :=
  Eq.refl true
private theorem edgesRaw75 : ((orderedEdges code75) == edges75) = true :=
  Eq.refl true
private theorem adjRaw75 :
    ((predecessorsFrom code75 vertices75 edges75).toList == adj75.toList) = true :=
  Eq.refl true

private theorem adjChecked75 :
    (letI := codeOrder code75; indexedPredecessors code75.graph) = adj75 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code75 vertices75 increasingRaw75,
    beq_iff_eq.mp edgesRaw75]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw75)

private theorem strict75 :
    4 * codeD code75 < (Fintype.card code75.Vertex - 6) * codeC code75 :=
  MostafaFinal.strict_of_compact code75 adj75 witness75 scaled75 1
    adjChecked75.symm bfsRaw75 scoresRaw75 marginRaw75

private theorem decoded75 : decodeKey 4 [17, 288, 289, 562, 820] = some code75 := by
  have hserial : serialCode code75 = [17, 288, 289, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code75 (by decide) (by decide +kernel)

private def code76 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 3, 3].get⟩
private def adj76 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [8, 9, 11], [2, 3], [3, 7], [6, 8], [4, 7], [4, 10], [9, 11], [4, 10]]
private def witness76 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (6, 2), (2, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled76 : Vector Nat 12 := #v[0, 20, 36, 56, 49, 0, 60, 60, 56, 9, 1, 9]
private def vertices76 : Vector code76.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code76.extra 4))⟩]
private def edges76 : List (code76.Vertex × code76.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code76.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw76 : bfsCheck 12 (adjData adj76) (witnessData witness76) = true :=
  Eq.refl true
private theorem scoresRaw76 : scoresCheck 12 2 (witnessData witness76) scaled76.toList = true :=
  Eq.refl true
private theorem marginRaw76 : marginCheck 12 (adjData adj76) scaled76.toList = true :=
  Eq.refl true
private theorem increasingRaw76 : increasing (vertices76.toList.map (vertexKey code76)) = true :=
  Eq.refl true
private theorem edgesRaw76 : ((orderedEdges code76) == edges76) = true :=
  Eq.refl true
private theorem adjRaw76 :
    ((predecessorsFrom code76 vertices76 edges76).toList == adj76.toList) = true :=
  Eq.refl true

private theorem adjChecked76 :
    (letI := codeOrder code76; indexedPredecessors code76.graph) = adj76 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code76 vertices76 increasingRaw76,
    beq_iff_eq.mp edgesRaw76]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw76)

private theorem strict76 :
    4 * codeD code76 < (Fintype.card code76.Vertex - 6) * codeC code76 :=
  MostafaFinal.strict_of_compact code76 adj76 witness76 scaled76 2
    adjChecked76.symm bfsRaw76 scoresRaw76 marginRaw76

private theorem decoded76 : decodeKey 4 [17, 288, 289, 563, 819] = some code76 := by
  have hserial : serialCode code76 = [17, 288, 289, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code76 (by decide) (by decide +kernel)

private def code77 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 0, 5].get⟩
private def adj77 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 7, 11], [2, 6], [3, 5], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]
private def witness77 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled77 : Vector Nat 12 := #v[0, 40, 86, 126, 128, 6, 14, 44, 20, 8, 20, 44]
private def vertices77 : Vector code77.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code77.extra 4))⟩]
private def edges77 : List (code77.Vertex × code77.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw77 : bfsCheck 12 (adjData adj77) (witnessData witness77) = true :=
  Eq.refl true
private theorem scoresRaw77 : scoresCheck 12 4 (witnessData witness77) scaled77.toList = true :=
  Eq.refl true
private theorem marginRaw77 : marginCheck 12 (adjData adj77) scaled77.toList = true :=
  Eq.refl true
private theorem increasingRaw77 : increasing (vertices77.toList.map (vertexKey code77)) = true :=
  Eq.refl true
private theorem edgesRaw77 : ((orderedEdges code77) == edges77) = true :=
  Eq.refl true
private theorem adjRaw77 :
    ((predecessorsFrom code77 vertices77 edges77).toList == adj77.toList) = true :=
  Eq.refl true

private theorem adjChecked77 :
    (letI := codeOrder code77; indexedPredecessors code77.graph) = adj77 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code77 vertices77 increasingRaw77,
    beq_iff_eq.mp edgesRaw77]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw77)

private theorem strict77 :
    4 * codeD code77 < (Fintype.card code77.Vertex - 6) * codeC code77 :=
  MostafaFinal.strict_of_compact code77 adj77 witness77 scaled77 4
    adjChecked77.symm bfsRaw77 scoresRaw77 marginRaw77

private theorem decoded77 : decodeKey 4 [17, 288, 290, 560, 821] = some code77 := by
  have hserial : serialCode code77 = [17, 288, 290, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code77 (by decide) (by decide +kernel)

private def code78 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 1, 4].get⟩
private def adj78 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [7, 8, 11], [2, 6], [3, 5], [3, 4], [4, 9], [8, 10], [9, 11], [4, 10]]
private def witness78 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled78 : Vector Nat 12 := #v[0, 20, 43, 63, 58, 3, 7, 60, 16, 2, 2, 16]
private def vertices78 : Vector code78.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code78.extra 4))⟩]
private def edges78 : List (code78.Vertex × code78.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code78.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code78.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code78.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code78.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw78 : bfsCheck 12 (adjData adj78) (witnessData witness78) = true :=
  Eq.refl true
private theorem scoresRaw78 : scoresCheck 12 2 (witnessData witness78) scaled78.toList = true :=
  Eq.refl true
private theorem marginRaw78 : marginCheck 12 (adjData adj78) scaled78.toList = true :=
  Eq.refl true
private theorem increasingRaw78 : increasing (vertices78.toList.map (vertexKey code78)) = true :=
  Eq.refl true
private theorem edgesRaw78 : ((orderedEdges code78) == edges78) = true :=
  Eq.refl true
private theorem adjRaw78 :
    ((predecessorsFrom code78 vertices78 edges78).toList == adj78.toList) = true :=
  Eq.refl true

private theorem adjChecked78 :
    (letI := codeOrder code78; indexedPredecessors code78.graph) = adj78 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code78 vertices78 increasingRaw78,
    beq_iff_eq.mp edgesRaw78]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw78)

private theorem strict78 :
    4 * codeD code78 < (Fintype.card code78.Vertex - 6) * codeC code78 :=
  MostafaFinal.strict_of_compact code78 adj78 witness78 scaled78 2
    adjChecked78.symm bfsRaw78 scoresRaw78 marginRaw78

private theorem decoded78 : decodeKey 4 [17, 288, 290, 561, 820] = some code78 := by
  have hserial : serialCode code78 = [17, 288, 290, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code78 (by decide) (by decide +kernel)

private def code79 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 2, 3].get⟩
private def adj79 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [8, 9, 11], [2, 6], [3, 5], [3, 8], [4, 7], [4, 10], [9, 11], [4, 10]]
private def witness79 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (2, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled79 : Vector Nat 12 := #v[0, 40, 86, 126, 98, 6, 14, 120, 112, 18, 2, 18]
private def vertices79 : Vector code79.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code79.extra 4))⟩]
private def edges79 : List (code79.Vertex × code79.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code79.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code79.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw79 : bfsCheck 12 (adjData adj79) (witnessData witness79) = true :=
  Eq.refl true
private theorem scoresRaw79 : scoresCheck 12 4 (witnessData witness79) scaled79.toList = true :=
  Eq.refl true
private theorem marginRaw79 : marginCheck 12 (adjData adj79) scaled79.toList = true :=
  Eq.refl true
private theorem increasingRaw79 : increasing (vertices79.toList.map (vertexKey code79)) = true :=
  Eq.refl true
private theorem edgesRaw79 : ((orderedEdges code79) == edges79) = true :=
  Eq.refl true
private theorem adjRaw79 :
    ((predecessorsFrom code79 vertices79 edges79).toList == adj79.toList) = true :=
  Eq.refl true

private theorem adjChecked79 :
    (letI := codeOrder code79; indexedPredecessors code79.graph) = adj79 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code79 vertices79 increasingRaw79,
    beq_iff_eq.mp edgesRaw79]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw79)

private theorem strict79 :
    4 * codeD code79 < (Fintype.card code79.Vertex - 6) * codeC code79 :=
  MostafaFinal.strict_of_compact code79 adj79 witness79 scaled79 4
    adjChecked79.symm bfsRaw79 scoresRaw79 marginRaw79

private theorem decoded79 : decodeKey 4 [17, 288, 290, 562, 819] = some code79 := by
  have hserial : serialCode code79 = [17, 288, 290, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code79 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 289, 562, 820],
  [17, 288, 289, 563, 819],
  [17, 288, 290, 560, 821],
  [17, 288, 290, 561, 820],
  [17, 288, 290, 562, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code75, code76, code77, code78, code79] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded75, decoded76, decoded77, decoded78, decoded79]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict75
  · exact strict76
  · exact strict77
  · exact strict78
  · exact strict79

end ScoreK4From0075To0080
