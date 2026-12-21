/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0085To0090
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

namespace ScoreK4From0085To0090

private def code85 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 2, 3].get⟩
private def adj85 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [8, 9, 11], [2, 3], [3, 8], [5, 7], [5, 10], [9, 11], [5, 10]]
private def witness85 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (7, 4), (5, 2), (6, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled85 : Vector Nat 12 := #v[0, 40, 74, 122, 42, 98, 42, 120, 112, 18, 2, 18]
private def vertices85 : Vector code85.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code85.extra 4))⟩]
private def edges85 : List (code85.Vertex × code85.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code85.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code85.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code85.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw85 : bfsCheck 12 (adjData adj85) (witnessData witness85) = true :=
  Eq.refl true
private theorem scoresRaw85 : scoresCheck 12 4 (witnessData witness85) scaled85.toList = true :=
  Eq.refl true
private theorem marginRaw85 : marginCheck 12 (adjData adj85) scaled85.toList = true :=
  Eq.refl true
private theorem increasingRaw85 : increasing (vertices85.toList.map (vertexKey code85)) = true :=
  Eq.refl true
private theorem edgesRaw85 : ((orderedEdges code85) == edges85) = true :=
  Eq.refl true
private theorem adjRaw85 :
    ((predecessorsFrom code85 vertices85 edges85).toList == adj85.toList) = true :=
  Eq.refl true

private theorem adjChecked85 :
    (letI := codeOrder code85; indexedPredecessors code85.graph) = adj85 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code85 vertices85 increasingRaw85,
    beq_iff_eq.mp edgesRaw85]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw85)

private theorem strict85 :
    4 * codeD code85 < (Fintype.card code85.Vertex - 6) * codeC code85 :=
  MostafaFinal.strict_of_compact code85 adj85 witness85 scaled85 4
    adjChecked85.symm bfsRaw85 scoresRaw85 marginRaw85

private theorem decoded85 : decodeKey 4 [17, 289, 289, 562, 819] = some code85 := by
  have hserial : serialCode code85 = [17, 289, 289, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code85 (by decide) (by decide +kernel)

private def code86 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 0, 4].get⟩
private def adj86 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 8, 11], [2, 7], [3, 6], [5, 9], [8, 10], [9, 11], [5, 10]]
private def witness86 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled86 : Vector Nat 12 := #v[0, 10, 19, 31, 18, 29, 3, 6, 8, 1, 1, 8]
private def vertices86 : Vector code86.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code86.extra 4))⟩]
private def edges86 : List (code86.Vertex × code86.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw86 : bfsCheck 12 (adjData adj86) (witnessData witness86) = true :=
  Eq.refl true
private theorem scoresRaw86 : scoresCheck 12 1 (witnessData witness86) scaled86.toList = true :=
  Eq.refl true
private theorem marginRaw86 : marginCheck 12 (adjData adj86) scaled86.toList = true :=
  Eq.refl true
private theorem increasingRaw86 : increasing (vertices86.toList.map (vertexKey code86)) = true :=
  Eq.refl true
private theorem edgesRaw86 : ((orderedEdges code86) == edges86) = true :=
  Eq.refl true
private theorem adjRaw86 :
    ((predecessorsFrom code86 vertices86 edges86).toList == adj86.toList) = true :=
  Eq.refl true

private theorem adjChecked86 :
    (letI := codeOrder code86; indexedPredecessors code86.graph) = adj86 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code86 vertices86 increasingRaw86,
    beq_iff_eq.mp edgesRaw86]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw86)

private theorem strict86 :
    4 * codeD code86 < (Fintype.card code86.Vertex - 6) * codeC code86 :=
  MostafaFinal.strict_of_compact code86 adj86 witness86 scaled86 1
    adjChecked86.symm bfsRaw86 scoresRaw86 marginRaw86

private theorem decoded86 : decodeKey 4 [17, 289, 290, 560, 820] = some code86 := by
  have hserial : serialCode code86 = [17, 289, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code86 (by decide) (by decide +kernel)

private def code87 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 1, 3].get⟩
private def adj87 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [8, 9, 11], [2, 7], [3, 6], [3, 5], [5, 10], [9, 11], [5, 10]]
private def witness87 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled87 : Vector Nat 12 := #v[0, 20, 38, 62, 36, 49, 6, 12, 56, 9, 1, 9]
private def vertices87 : Vector code87.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code87.extra 4))⟩]
private def edges87 : List (code87.Vertex × code87.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code87.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code87.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw87 : bfsCheck 12 (adjData adj87) (witnessData witness87) = true :=
  Eq.refl true
private theorem scoresRaw87 : scoresCheck 12 2 (witnessData witness87) scaled87.toList = true :=
  Eq.refl true
private theorem marginRaw87 : marginCheck 12 (adjData adj87) scaled87.toList = true :=
  Eq.refl true
private theorem increasingRaw87 : increasing (vertices87.toList.map (vertexKey code87)) = true :=
  Eq.refl true
private theorem edgesRaw87 : ((orderedEdges code87) == edges87) = true :=
  Eq.refl true
private theorem adjRaw87 :
    ((predecessorsFrom code87 vertices87 edges87).toList == adj87.toList) = true :=
  Eq.refl true

private theorem adjChecked87 :
    (letI := codeOrder code87; indexedPredecessors code87.graph) = adj87 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code87 vertices87 increasingRaw87,
    beq_iff_eq.mp edgesRaw87]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw87)

private theorem strict87 :
    4 * codeD code87 < (Fintype.card code87.Vertex - 6) * codeC code87 :=
  MostafaFinal.strict_of_compact code87 adj87 witness87 scaled87 2
    adjChecked87.symm bfsRaw87 scoresRaw87 marginRaw87

private theorem decoded87 : decodeKey 4 [17, 289, 290, 561, 819] = some code87 := by
  have hserial : serialCode code87 = [17, 289, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code87 (by decide) (by decide +kernel)

private def code88 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 0, 3].get⟩
private def adj88 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 9, 11], [2, 7], [6, 8], [3, 7], [5, 10], [9, 11], [5, 10]]
private def witness88 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled88 : Vector Nat 12 := #v[0, 40, 88, 124, 76, 98, 20, 20, 32, 18, 2, 18]
private def vertices88 : Vector code88.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code88.extra 4))⟩]
private def edges88 : List (code88.Vertex × code88.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code88.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code88.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw88 : bfsCheck 12 (adjData adj88) (witnessData witness88) = true :=
  Eq.refl true
private theorem scoresRaw88 : scoresCheck 12 4 (witnessData witness88) scaled88.toList = true :=
  Eq.refl true
private theorem marginRaw88 : marginCheck 12 (adjData adj88) scaled88.toList = true :=
  Eq.refl true
private theorem increasingRaw88 : increasing (vertices88.toList.map (vertexKey code88)) = true :=
  Eq.refl true
private theorem edgesRaw88 : ((orderedEdges code88) == edges88) = true :=
  Eq.refl true
private theorem adjRaw88 :
    ((predecessorsFrom code88 vertices88 edges88).toList == adj88.toList) = true :=
  Eq.refl true

private theorem adjChecked88 :
    (letI := codeOrder code88; indexedPredecessors code88.graph) = adj88 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code88 vertices88 increasingRaw88,
    beq_iff_eq.mp edgesRaw88]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw88)

private theorem strict88 :
    4 * codeD code88 < (Fintype.card code88.Vertex - 6) * codeC code88 :=
  MostafaFinal.strict_of_compact code88 adj88 witness88 scaled88 4
    adjChecked88.symm bfsRaw88 scoresRaw88 marginRaw88

private theorem decoded88 : decodeKey 4 [17, 289, 291, 560, 819] = some code88 := by
  have hserial : serialCode code88 = [17, 289, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code88 (by decide) (by decide +kernel)

private def code89 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 0, 3].get⟩
private def adj89 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 8], [2, 6], [3, 9, 11], [3, 4], [2, 8], [3, 7], [5, 10], [9, 11], [5, 10]]
private def witness89 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (6, 4), (3, 2), (5, 2), (2, 2), (4, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled89 : Vector Nat 12 := #v[0, 40, 80, 120, 44, 98, 52, 44, 52, 18, 2, 18]
private def vertices89 : Vector code89.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code89.extra 4))⟩]
private def edges89 : List (code89.Vertex × code89.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code89.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code89.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code89.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code89.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw89 : bfsCheck 12 (adjData adj89) (witnessData witness89) = true :=
  Eq.refl true
private theorem scoresRaw89 : scoresCheck 12 4 (witnessData witness89) scaled89.toList = true :=
  Eq.refl true
private theorem marginRaw89 : marginCheck 12 (adjData adj89) scaled89.toList = true :=
  Eq.refl true
private theorem increasingRaw89 : increasing (vertices89.toList.map (vertexKey code89)) = true :=
  Eq.refl true
private theorem edgesRaw89 : ((orderedEdges code89) == edges89) = true :=
  Eq.refl true
private theorem adjRaw89 :
    ((predecessorsFrom code89 vertices89 edges89).toList == adj89.toList) = true :=
  Eq.refl true

private theorem adjChecked89 :
    (letI := codeOrder code89; indexedPredecessors code89.graph) = adj89 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code89 vertices89 increasingRaw89,
    beq_iff_eq.mp edgesRaw89]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw89)

private theorem strict89 :
    4 * codeD code89 < (Fintype.card code89.Vertex - 6) * codeC code89 :=
  MostafaFinal.strict_of_compact code89 adj89 witness89 scaled89 4
    adjChecked89.symm bfsRaw89 scoresRaw89 marginRaw89

private theorem decoded89 : decodeKey 4 [17, 290, 290, 560, 819] = some code89 := by
  have hserial : serialCode code89 = [17, 290, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code89 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 289, 562, 819],
  [17, 289, 290, 560, 820],
  [17, 289, 290, 561, 819],
  [17, 289, 291, 560, 819],
  [17, 290, 290, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code85, code86, code87, code88, code89] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded85, decoded86, decoded87, decoded88, decoded89]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict85
  · exact strict86
  · exact strict87
  · exact strict88
  · exact strict89

end ScoreK4From0085To0090
