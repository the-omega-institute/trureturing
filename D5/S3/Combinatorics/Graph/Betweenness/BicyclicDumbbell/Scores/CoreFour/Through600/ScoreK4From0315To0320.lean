/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0315To0320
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

namespace ScoreK4From0315To0320

private def code315 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 3, 0, 3].get⟩
private def adj315 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 9], [4, 11, 13], [3, 10], [2, 8], [7, 9], [4, 8], [2, 6], [5, 12], [11, 13], [5, 12]]
private def witness315 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (7, 1), (4, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 2), (2, 2), (6, 2), (5, 2), (5, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled315 : Vector Nat 14 := #v[0, 24, 90, 44, 84, 61, 60, 12, 2, 10, 72, 11, 1, 11]
private def vertices315 : Vector code315.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code315.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code315.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code315.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code315.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code315.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code315.extra 4))⟩]
private def edges315 : List (code315.Vertex × code315.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code315.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code315.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code315.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code315.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code315.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code315.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code315.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code315.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code315.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code315.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code315.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code315.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code315.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code315.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code315.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code315.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw315 : bfsCheck 14 (adjData adj315) (witnessData witness315) = true :=
  Eq.refl true
private theorem scoresRaw315 : scoresCheck 14 2 (witnessData witness315) scaled315.toList = true :=
  Eq.refl true
private theorem marginRaw315 : marginCheck 14 (adjData adj315) scaled315.toList = true :=
  Eq.refl true
private theorem increasingRaw315 : increasing (vertices315.toList.map (vertexKey code315)) = true :=
  Eq.refl true
private theorem edgesRaw315 : ((orderedEdges code315) == edges315) = true :=
  Eq.refl true
private theorem adjRaw315 :
    ((predecessorsFrom code315 vertices315 edges315).toList == adj315.toList) = true :=
  Eq.refl true

private theorem adjChecked315 :
    (letI := codeOrder code315; indexedPredecessors code315.graph) = adj315 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code315 vertices315 increasingRaw315,
    beq_iff_eq.mp edgesRaw315]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw315)

private theorem strict315 :
    4 * codeD code315 < (Fintype.card code315.Vertex - 6) * codeC code315 :=
  MostafaFinal.strict_of_compact code315 adj315 witness315 scaled315 2
    adjChecked315.symm bfsRaw315 scoresRaw315 marginRaw315

private theorem decoded315 : decodeKey 4 [20, 288, 291, 560, 819] = some code315 := by
  have hserial : serialCode code315 = [20, 288, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code315 (by decide) (by decide +kernel)

private def code316 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 1, 1, 0, 4].get⟩
private def adj316 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 6, 8], [2, 4], [4, 10, 13], [3, 9], [2, 4], [2, 7], [6, 11], [10, 12], [11, 13], [6, 12]]
private def witness316 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 2), (6, 1), (8, 2), (3, 1), (6, 1), (4, 1), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (5, 1), (7, 2), (2, 1), (5, 1), (3, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (6, 2), (1, 1), (4, 1), (2, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (0, 1), (1, 1), (1, 1), (4, 2), (1, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (0, 1), (5, 2), (2, 1), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (0, 1), (3, 1), (1, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 2), (1, 1), (2, 1), (0, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (5, 2), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 1), (4, 1), (2, 1), (7, 2), (4, 1), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 1), (4, 1), (2, 1), (7, 2), (4, 1), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (5, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled316 : Vector Nat 14 := #v[0, 24, 81, 44, 81, 36, 74, 60, 36, 72, 20, 2, 2, 20]
private def vertices316 : Vector code316.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code316.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code316.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code316.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code316.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code316.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code316.extra 4))⟩]
private def edges316 : List (code316.Vertex × code316.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code316.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code316.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code316.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code316.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code316.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code316.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code316.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code316.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code316.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code316.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code316.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code316.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code316.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code316.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code316.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code316.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw316 : bfsCheck 14 (adjData adj316) (witnessData witness316) = true :=
  Eq.refl true
private theorem scoresRaw316 : scoresCheck 14 2 (witnessData witness316) scaled316.toList = true :=
  Eq.refl true
private theorem marginRaw316 : marginCheck 14 (adjData adj316) scaled316.toList = true :=
  Eq.refl true
private theorem increasingRaw316 : increasing (vertices316.toList.map (vertexKey code316)) = true :=
  Eq.refl true
private theorem edgesRaw316 : ((orderedEdges code316) == edges316) = true :=
  Eq.refl true
private theorem adjRaw316 :
    ((predecessorsFrom code316 vertices316 edges316).toList == adj316.toList) = true :=
  Eq.refl true

private theorem adjChecked316 :
    (letI := codeOrder code316; indexedPredecessors code316.graph) = adj316 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code316 vertices316 increasingRaw316,
    beq_iff_eq.mp edgesRaw316]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw316)

private theorem strict316 :
    4 * codeD code316 < (Fintype.card code316.Vertex - 6) * codeC code316 :=
  MostafaFinal.strict_of_compact code316 adj316 witness316 scaled316 2
    adjChecked316.symm bfsRaw316 scoresRaw316 marginRaw316

private theorem decoded316 : decodeKey 4 [20, 289, 289, 560, 820] = some code316 := by
  have hserial : serialCode code316 = [20, 289, 289, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code316 (by decide) (by decide +kernel)

private def code317 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 1, 1, 1, 3].get⟩
private def adj317 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 8, 10], [2, 4], [10, 11, 13], [3, 9], [2, 4], [2, 7], [4, 6], [6, 12], [11, 13], [6, 12]]
private def witness317 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 2), (6, 1), (9, 2), (3, 1), (6, 1), (4, 1), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (5, 1), (8, 2), (2, 1), (5, 1), (3, 1), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (1, 1), (4, 2), (2, 1), (1, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (7, 2), (1, 1), (4, 1), (2, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (1, 1), (3, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (0, 1), (6, 2), (3, 1), (5, 2), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (6, 2), (0, 1), (3, 1), (1, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 1), (4, 1), (1, 1), (7, 2), (4, 1), (6, 2), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (6, 4), (9, 4), (4, 2), (5, 2), (2, 2), (8, 4), (5, 2), (7, 4), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 1), (4, 1), (1, 1), (7, 2), (4, 1), (6, 2), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled317 : Vector Nat 14 := #v[0, 48, 162, 88, 162, 72, 122, 120, 72, 144, 144, 22, 2, 22]
private def vertices317 : Vector code317.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code317.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code317.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code317.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code317.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code317.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code317.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code317.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code317.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code317.extra 4))⟩]
private def edges317 : List (code317.Vertex × code317.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code317.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code317.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code317.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code317.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code317.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code317.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code317.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code317.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code317.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code317.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code317.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code317.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code317.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code317.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code317.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code317.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code317.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code317.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code317.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw317 : bfsCheck 14 (adjData adj317) (witnessData witness317) = true :=
  Eq.refl true
private theorem scoresRaw317 : scoresCheck 14 4 (witnessData witness317) scaled317.toList = true :=
  Eq.refl true
private theorem marginRaw317 : marginCheck 14 (adjData adj317) scaled317.toList = true :=
  Eq.refl true
private theorem increasingRaw317 : increasing (vertices317.toList.map (vertexKey code317)) = true :=
  Eq.refl true
private theorem edgesRaw317 : ((orderedEdges code317) == edges317) = true :=
  Eq.refl true
private theorem adjRaw317 :
    ((predecessorsFrom code317 vertices317 edges317).toList == adj317.toList) = true :=
  Eq.refl true

private theorem adjChecked317 :
    (letI := codeOrder code317; indexedPredecessors code317.graph) = adj317 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code317 vertices317 increasingRaw317,
    beq_iff_eq.mp edgesRaw317]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw317)

private theorem strict317 :
    4 * codeD code317 < (Fintype.card code317.Vertex - 6) * codeC code317 :=
  MostafaFinal.strict_of_compact code317 adj317 witness317 scaled317 4
    adjChecked317.symm bfsRaw317 scoresRaw317 marginRaw317

private theorem decoded317 : decodeKey 4 [20, 289, 289, 561, 819] = some code317 := by
  have hserial : serialCode code317 = [20, 289, 289, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code317 (by decide) (by decide +kernel)

private def code318 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 1, 2, 0, 3].get⟩
private def adj318 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 9], [2, 4], [4, 11, 13], [3, 10], [2, 9], [4, 8], [2, 7], [6, 12], [11, 13], [6, 12]]
private def witness318 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (4, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (3, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (4, 1), (3, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 2), (4, 2), (2, 2), (7, 2), (5, 2), (4, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (4, 1), (3, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled318 : Vector Nat 14 := #v[0, 24, 82, 44, 74, 60, 61, 60, 12, 10, 72, 11, 1, 11]
private def vertices318 : Vector code318.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code318.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code318.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code318.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code318.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code318.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code318.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code318.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code318.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code318.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code318.extra 4))⟩]
private def edges318 : List (code318.Vertex × code318.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code318.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code318.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code318.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code318.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code318.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code318.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code318.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code318.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code318.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code318.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code318.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code318.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code318.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code318.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code318.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code318.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code318.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code318.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code318.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code318.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw318 : bfsCheck 14 (adjData adj318) (witnessData witness318) = true :=
  Eq.refl true
private theorem scoresRaw318 : scoresCheck 14 2 (witnessData witness318) scaled318.toList = true :=
  Eq.refl true
private theorem marginRaw318 : marginCheck 14 (adjData adj318) scaled318.toList = true :=
  Eq.refl true
private theorem increasingRaw318 : increasing (vertices318.toList.map (vertexKey code318)) = true :=
  Eq.refl true
private theorem edgesRaw318 : ((orderedEdges code318) == edges318) = true :=
  Eq.refl true
private theorem adjRaw318 :
    ((predecessorsFrom code318 vertices318 edges318).toList == adj318.toList) = true :=
  Eq.refl true

private theorem adjChecked318 :
    (letI := codeOrder code318; indexedPredecessors code318.graph) = adj318 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code318 vertices318 increasingRaw318,
    beq_iff_eq.mp edgesRaw318]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw318)

private theorem strict318 :
    4 * codeD code318 < (Fintype.card code318.Vertex - 6) * codeC code318 :=
  MostafaFinal.strict_of_compact code318 adj318 witness318 scaled318 2
    adjChecked318.symm bfsRaw318 scoresRaw318 marginRaw318

private theorem decoded318 : decodeKey 4 [20, 289, 290, 560, 819] = some code318 := by
  have hserial : serialCode code318 = [20, 289, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code318 (by decide) (by decide +kernel)

private def code319 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[5, 0, 2, 0, 3].get⟩
private def adj319 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 8], [4, 11, 13], [3, 9], [2, 8], [4, 7], [6, 10], [2, 9], [5, 12], [11, 13], [5, 12]]
private def witness319 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (8, 2), (4, 1), (5, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (7, 2), (3, 1), (4, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 2), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (3, 2), (2, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (5, 2), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (3, 2), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (2, 1), (5, 2), (1, 1), (0, 1), (4, 2), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 2), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (4, 2), (3, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (3, 2), (2, 2), (7, 2), (5, 4), (4, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (4, 2), (3, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled319 : Vector Nat 14 := #v[0, 48, 178, 88, 158, 122, 120, 14, 10, 144, 160, 22, 2, 22]
private def vertices319 : Vector code319.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code319.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code319.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code319.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code319.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code319.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code319.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code319.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code319.extra 4))⟩]
private def edges319 : List (code319.Vertex × code319.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code319.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code319.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code319.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code319.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code319.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code319.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code319.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code319.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code319.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code319.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code319.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code319.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code319.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code319.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code319.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code319.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code319.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code319.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw319 : bfsCheck 14 (adjData adj319) (witnessData witness319) = true :=
  Eq.refl true
private theorem scoresRaw319 : scoresCheck 14 4 (witnessData witness319) scaled319.toList = true :=
  Eq.refl true
private theorem marginRaw319 : marginCheck 14 (adjData adj319) scaled319.toList = true :=
  Eq.refl true
private theorem increasingRaw319 : increasing (vertices319.toList.map (vertexKey code319)) = true :=
  Eq.refl true
private theorem edgesRaw319 : ((orderedEdges code319) == edges319) = true :=
  Eq.refl true
private theorem adjRaw319 :
    ((predecessorsFrom code319 vertices319 edges319).toList == adj319.toList) = true :=
  Eq.refl true

private theorem adjChecked319 :
    (letI := codeOrder code319; indexedPredecessors code319.graph) = adj319 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code319 vertices319 increasingRaw319,
    beq_iff_eq.mp edgesRaw319]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw319)

private theorem strict319 :
    4 * codeD code319 < (Fintype.card code319.Vertex - 6) * codeC code319 :=
  MostafaFinal.strict_of_compact code319 adj319 witness319 scaled319 4
    adjChecked319.symm bfsRaw319 scoresRaw319 marginRaw319

private theorem decoded319 : decodeKey 4 [21, 288, 290, 560, 819] = some code319 := by
  have hserial : serialCode code319 = [21, 288, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code319 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [20, 288, 291, 560, 819],
  [20, 289, 289, 560, 820],
  [20, 289, 289, 561, 819],
  [20, 289, 290, 560, 819],
  [21, 288, 290, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code315, code316, code317, code318, code319] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded315, decoded316, decoded317, decoded318, decoded319]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict315
  · exact strict316
  · exact strict317
  · exact strict318
  · exact strict319

end ScoreK4From0315To0320
