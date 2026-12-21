/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0215To0220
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

namespace ScoreK4From0215To0220

private def code215 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 3, 4].get⟩
private def adj215 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [9, 10, 13], [1, 6], [2, 5], [2, 8], [7, 9], [4, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness215 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (2, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (2, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled215 : Vector Nat 14 := #v[0, 13, 41, 18, 37, 2, 9, 42, 42, 40, 10, 1, 1, 10]
private def vertices215 : Vector code215.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code215.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code215.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code215.extra 4))⟩]
private def edges215 : List (code215.Vertex × code215.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code215.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code215.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code215.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code215.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code215.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code215.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code215.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code215.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code215.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code215.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code215.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code215.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw215 : bfsCheck 14 (adjData adj215) (witnessData witness215) = true :=
  Eq.refl true
private theorem scoresRaw215 : scoresCheck 14 1 (witnessData witness215) scaled215.toList = true :=
  Eq.refl true
private theorem marginRaw215 : marginCheck 14 (adjData adj215) scaled215.toList = true :=
  Eq.refl true
private theorem increasingRaw215 : increasing (vertices215.toList.map (vertexKey code215)) = true :=
  Eq.refl true
private theorem edgesRaw215 : ((orderedEdges code215) == edges215) = true :=
  Eq.refl true
private theorem adjRaw215 :
    ((predecessorsFrom code215 vertices215 edges215).toList == adj215.toList) = true :=
  Eq.refl true

private theorem adjChecked215 :
    (letI := codeOrder code215; indexedPredecessors code215.graph) = adj215 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code215 vertices215 increasingRaw215,
    beq_iff_eq.mp edgesRaw215]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw215)

private theorem strict215 :
    4 * codeD code215 < (Fintype.card code215.Vertex - 6) * codeC code215 :=
  MostafaFinal.strict_of_compact code215 adj215 witness215 scaled215 1
    adjChecked215.symm bfsRaw215 scoresRaw215 marginRaw215

private theorem decoded215 : decodeKey 4 [16, 289, 290, 563, 820] = some code215 := by
  have hserial : serialCode code215 = [16, 289, 290, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code215 (by decide) (by decide +kernel)

private def code216 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 4, 3].get⟩
private def adj216 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [10, 11, 13], [1, 6], [2, 5], [2, 8], [7, 9], [8, 10], [4, 9], [4, 12], [11, 13], [4, 12]]
private def witness216 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (8, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (7, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (0, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (7, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (6, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (1, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (2, 2), (9, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (1, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled216 : Vector Nat 14 := #v[0, 26, 82, 36, 61, 4, 18, 84, 84, 80, 72, 11, 1, 11]
private def vertices216 : Vector code216.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code216.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code216.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code216.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code216.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code216.extra 4))⟩]
private def edges216 : List (code216.Vertex × code216.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code216.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code216.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code216.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code216.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code216.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code216.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code216.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code216.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code216.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code216.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code216.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code216.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code216.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code216.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code216.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw216 : bfsCheck 14 (adjData adj216) (witnessData witness216) = true :=
  Eq.refl true
private theorem scoresRaw216 : scoresCheck 14 2 (witnessData witness216) scaled216.toList = true :=
  Eq.refl true
private theorem marginRaw216 : marginCheck 14 (adjData adj216) scaled216.toList = true :=
  Eq.refl true
private theorem increasingRaw216 : increasing (vertices216.toList.map (vertexKey code216)) = true :=
  Eq.refl true
private theorem edgesRaw216 : ((orderedEdges code216) == edges216) = true :=
  Eq.refl true
private theorem adjRaw216 :
    ((predecessorsFrom code216 vertices216 edges216).toList == adj216.toList) = true :=
  Eq.refl true

private theorem adjChecked216 :
    (letI := codeOrder code216; indexedPredecessors code216.graph) = adj216 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code216 vertices216 increasingRaw216,
    beq_iff_eq.mp edgesRaw216]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw216)

private theorem strict216 :
    4 * codeD code216 < (Fintype.card code216.Vertex - 6) * codeC code216 :=
  MostafaFinal.strict_of_compact code216 adj216 witness216 scaled216 2
    adjChecked216.symm bfsRaw216 scoresRaw216 marginRaw216

private theorem decoded216 : decodeKey 4 [16, 289, 290, 564, 819] = some code216 := by
  have hserial : serialCode code216 = [16, 289, 290, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code216 (by decide) (by decide +kernel)

private def code217 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 0, 6].get⟩
private def adj217 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 8, 13], [1, 6], [5, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness217 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled217 : Vector Nat 14 := #v[0, 35, 89, 42, 90, 7, 12, 25, 34, 20, 6, 6, 20, 34]
private def vertices217 : Vector code217.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code217.extra 4))⟩]
private def edges217 : List (code217.Vertex × code217.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code217.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code217.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code217.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code217.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw217 : bfsCheck 14 (adjData adj217) (witnessData witness217) = true :=
  Eq.refl true
private theorem scoresRaw217 : scoresCheck 14 2 (witnessData witness217) scaled217.toList = true :=
  Eq.refl true
private theorem marginRaw217 : marginCheck 14 (adjData adj217) scaled217.toList = true :=
  Eq.refl true
private theorem increasingRaw217 : increasing (vertices217.toList.map (vertexKey code217)) = true :=
  Eq.refl true
private theorem edgesRaw217 : ((orderedEdges code217) == edges217) = true :=
  Eq.refl true
private theorem adjRaw217 :
    ((predecessorsFrom code217 vertices217 edges217).toList == adj217.toList) = true :=
  Eq.refl true

private theorem adjChecked217 :
    (letI := codeOrder code217; indexedPredecessors code217.graph) = adj217 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code217 vertices217 increasingRaw217,
    beq_iff_eq.mp edgesRaw217]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw217)

private theorem strict217 :
    4 * codeD code217 < (Fintype.card code217.Vertex - 6) * codeC code217 :=
  MostafaFinal.strict_of_compact code217 adj217 witness217 scaled217 2
    adjChecked217.symm bfsRaw217 scoresRaw217 marginRaw217

private theorem decoded217 : decodeKey 4 [16, 289, 291, 560, 822] = some code217 := by
  have hserial : serialCode code217 = [16, 289, 291, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code217 (by decide) (by decide +kernel)

private def code218 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 1, 5].get⟩
private def adj218 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [8, 9, 13], [1, 6], [5, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness218 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (8, 4), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled218 : Vector Nat 14 := #v[0, 70, 178, 84, 168, 14, 24, 50, 168, 56, 24, 8, 24, 56]
private def vertices218 : Vector code218.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code218.extra 4))⟩]
private def edges218 : List (code218.Vertex × code218.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code218.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code218.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code218.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code218.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code218.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code218.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code218.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code218.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw218 : bfsCheck 14 (adjData adj218) (witnessData witness218) = true :=
  Eq.refl true
private theorem scoresRaw218 : scoresCheck 14 4 (witnessData witness218) scaled218.toList = true :=
  Eq.refl true
private theorem marginRaw218 : marginCheck 14 (adjData adj218) scaled218.toList = true :=
  Eq.refl true
private theorem increasingRaw218 : increasing (vertices218.toList.map (vertexKey code218)) = true :=
  Eq.refl true
private theorem edgesRaw218 : ((orderedEdges code218) == edges218) = true :=
  Eq.refl true
private theorem adjRaw218 :
    ((predecessorsFrom code218 vertices218 edges218).toList == adj218.toList) = true :=
  Eq.refl true

private theorem adjChecked218 :
    (letI := codeOrder code218; indexedPredecessors code218.graph) = adj218 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code218 vertices218 increasingRaw218,
    beq_iff_eq.mp edgesRaw218]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw218)

private theorem strict218 :
    4 * codeD code218 < (Fintype.card code218.Vertex - 6) * codeC code218 :=
  MostafaFinal.strict_of_compact code218 adj218 witness218 scaled218 4
    adjChecked218.symm bfsRaw218 scoresRaw218 marginRaw218

private theorem decoded218 : decodeKey 4 [16, 289, 291, 561, 821] = some code218 := by
  have hserial : serialCode code218 = [16, 289, 291, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code218 (by decide) (by decide +kernel)

private def code219 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 2, 4].get⟩
private def adj219 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [9, 10, 13], [1, 6], [5, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness219 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (6, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled219 : Vector Nat 14 := #v[0, 35, 89, 42, 74, 7, 12, 25, 84, 80, 20, 2, 2, 20]
private def vertices219 : Vector code219.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code219.extra 4))⟩]
private def edges219 : List (code219.Vertex × code219.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code219.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code219.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code219.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code219.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code219.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code219.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw219 : bfsCheck 14 (adjData adj219) (witnessData witness219) = true :=
  Eq.refl true
private theorem scoresRaw219 : scoresCheck 14 2 (witnessData witness219) scaled219.toList = true :=
  Eq.refl true
private theorem marginRaw219 : marginCheck 14 (adjData adj219) scaled219.toList = true :=
  Eq.refl true
private theorem increasingRaw219 : increasing (vertices219.toList.map (vertexKey code219)) = true :=
  Eq.refl true
private theorem edgesRaw219 : ((orderedEdges code219) == edges219) = true :=
  Eq.refl true
private theorem adjRaw219 :
    ((predecessorsFrom code219 vertices219 edges219).toList == adj219.toList) = true :=
  Eq.refl true

private theorem adjChecked219 :
    (letI := codeOrder code219; indexedPredecessors code219.graph) = adj219 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code219 vertices219 increasingRaw219,
    beq_iff_eq.mp edgesRaw219]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw219)

private theorem strict219 :
    4 * codeD code219 < (Fintype.card code219.Vertex - 6) * codeC code219 :=
  MostafaFinal.strict_of_compact code219 adj219 witness219 scaled219 2
    adjChecked219.symm bfsRaw219 scoresRaw219 marginRaw219

private theorem decoded219 : decodeKey 4 [16, 289, 291, 562, 820] = some code219 := by
  have hserial : serialCode code219 = [16, 289, 291, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code219 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 290, 563, 820],
  [16, 289, 290, 564, 819],
  [16, 289, 291, 560, 822],
  [16, 289, 291, 561, 821],
  [16, 289, 291, 562, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code215, code216, code217, code218, code219] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded215, decoded216, decoded217, decoded218, decoded219]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict215
  · exact strict216
  · exact strict217
  · exact strict218
  · exact strict219

end ScoreK4From0215To0220
