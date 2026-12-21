/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0310To0315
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

namespace ScoreK4From0310To0315

private def code310 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 2, 1, 3].get⟩
private def adj310 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 10], [2, 4], [10, 11, 13], [2, 3], [2, 9], [4, 8], [4, 6], [6, 12], [11, 13], [6, 12]]
private def witness310 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (8, 1), (3, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 1), (2, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (6, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (0, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (1, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 2), (5, 2), (2, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (1, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled310 : Vector Nat 14 := #v[0, 24, 74, 44, 82, 60, 61, 60, 10, 12, 72, 11, 1, 11]
private def vertices310 : Vector code310.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code310.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code310.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code310.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code310.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code310.extra 4))⟩]
private def edges310 : List (code310.Vertex × code310.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code310.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code310.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code310.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code310.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code310.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code310.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code310.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code310.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code310.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code310.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code310.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code310.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code310.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code310.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code310.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw310 : bfsCheck 14 (adjData adj310) (witnessData witness310) = true :=
  Eq.refl true
private theorem scoresRaw310 : scoresCheck 14 2 (witnessData witness310) scaled310.toList = true :=
  Eq.refl true
private theorem marginRaw310 : marginCheck 14 (adjData adj310) scaled310.toList = true :=
  Eq.refl true
private theorem increasingRaw310 : increasing (vertices310.toList.map (vertexKey code310)) = true :=
  Eq.refl true
private theorem edgesRaw310 : ((orderedEdges code310) == edges310) = true :=
  Eq.refl true
private theorem adjRaw310 :
    ((predecessorsFrom code310 vertices310 edges310).toList == adj310.toList) = true :=
  Eq.refl true

private theorem adjChecked310 :
    (letI := codeOrder code310; indexedPredecessors code310.graph) = adj310 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code310 vertices310 increasingRaw310,
    beq_iff_eq.mp edgesRaw310]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw310)

private theorem strict310 :
    4 * codeD code310 < (Fintype.card code310.Vertex - 6) * codeC code310 :=
  MostafaFinal.strict_of_compact code310 adj310 witness310 scaled310 2
    adjChecked310.symm bfsRaw310 scoresRaw310 marginRaw310

private theorem decoded310 : decodeKey 4 [19, 289, 290, 561, 819] = some code310 := by
  have hserial : serialCode code310 = [19, 289, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code310 (by decide) (by decide +kernel)

private def code311 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 3, 0, 3].get⟩
private def adj311 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 10], [2, 4], [4, 11, 13], [2, 3], [2, 9], [8, 10], [4, 9], [6, 12], [11, 13], [6, 12]]
private def witness311 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 2), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (2, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 2), (4, 2), (2, 2), (6, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled311 : Vector Nat 14 := #v[0, 48, 160, 88, 160, 120, 122, 120, 32, 24, 32, 22, 2, 22]
private def vertices311 : Vector code311.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code311.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code311.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code311.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code311.extra 4))⟩]
private def edges311 : List (code311.Vertex × code311.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code311.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code311.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code311.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code311.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code311.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code311.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code311.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code311.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code311.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code311.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code311.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code311.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code311.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code311.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw311 : bfsCheck 14 (adjData adj311) (witnessData witness311) = true :=
  Eq.refl true
private theorem scoresRaw311 : scoresCheck 14 4 (witnessData witness311) scaled311.toList = true :=
  Eq.refl true
private theorem marginRaw311 : marginCheck 14 (adjData adj311) scaled311.toList = true :=
  Eq.refl true
private theorem increasingRaw311 : increasing (vertices311.toList.map (vertexKey code311)) = true :=
  Eq.refl true
private theorem edgesRaw311 : ((orderedEdges code311) == edges311) = true :=
  Eq.refl true
private theorem adjRaw311 :
    ((predecessorsFrom code311 vertices311 edges311).toList == adj311.toList) = true :=
  Eq.refl true

private theorem adjChecked311 :
    (letI := codeOrder code311; indexedPredecessors code311.graph) = adj311 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code311 vertices311 increasingRaw311,
    beq_iff_eq.mp edgesRaw311]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw311)

private theorem strict311 :
    4 * codeD code311 < (Fintype.card code311.Vertex - 6) * codeC code311 :=
  MostafaFinal.strict_of_compact code311 adj311 witness311 scaled311 4
    adjChecked311.symm bfsRaw311 scoresRaw311 marginRaw311

private theorem decoded311 : decodeKey 4 [19, 289, 291, 560, 819] = some code311 := by
  have hserial : serialCode code311 = [19, 289, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code311 (by decide) (by decide +kernel)

private def code312 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 2, 2, 0, 3].get⟩
private def adj312 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [6, 7, 10], [2, 7], [4, 11, 13], [4, 5], [2, 3], [2, 10], [4, 9], [6, 12], [11, 13], [6, 12]]
private def witness312 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 2), (5, 1), (8, 2), (6, 1), (3, 1), (5, 1), (6, 1), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 2), (4, 1), (7, 2), (5, 1), (2, 1), (4, 1), (5, 1), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 2), (3, 1), (6, 2), (4, 1), (1, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (6, 4), (8, 4), (3, 2), (5, 2), (2, 2), (4, 2), (7, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled312 : Vector Nat 14 := #v[0, 48, 152, 88, 152, 72, 122, 72, 120, 72, 72, 22, 2, 22]
private def vertices312 : Vector code312.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code312.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code312.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code312.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code312.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code312.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code312.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code312.extra 4))⟩]
private def edges312 : List (code312.Vertex × code312.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code312.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code312.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code312.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code312.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code312.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code312.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code312.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code312.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code312.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code312.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code312.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code312.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code312.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code312.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code312.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code312.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code312.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw312 : bfsCheck 14 (adjData adj312) (witnessData witness312) = true :=
  Eq.refl true
private theorem scoresRaw312 : scoresCheck 14 4 (witnessData witness312) scaled312.toList = true :=
  Eq.refl true
private theorem marginRaw312 : marginCheck 14 (adjData adj312) scaled312.toList = true :=
  Eq.refl true
private theorem increasingRaw312 : increasing (vertices312.toList.map (vertexKey code312)) = true :=
  Eq.refl true
private theorem edgesRaw312 : ((orderedEdges code312) == edges312) = true :=
  Eq.refl true
private theorem adjRaw312 :
    ((predecessorsFrom code312 vertices312 edges312).toList == adj312.toList) = true :=
  Eq.refl true

private theorem adjChecked312 :
    (letI := codeOrder code312; indexedPredecessors code312.graph) = adj312 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code312 vertices312 increasingRaw312,
    beq_iff_eq.mp edgesRaw312]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw312)

private theorem strict312 :
    4 * codeD code312 < (Fintype.card code312.Vertex - 6) * codeC code312 :=
  MostafaFinal.strict_of_compact code312 adj312 witness312 scaled312 4
    adjChecked312.symm bfsRaw312 scoresRaw312 marginRaw312

private theorem decoded312 : decodeKey 4 [19, 290, 290, 560, 819] = some code312 := by
  have hserial : serialCode code312 = [19, 290, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code312 (by decide) (by decide +kernel)

private def code313 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 2, 0, 4].get⟩
private def adj313 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 8], [4, 10, 13], [3, 9], [2, 8], [4, 7], [2, 6], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness313 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 2), (4, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 2), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 2), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (2, 1), (4, 2), (1, 1), (0, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 2), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 2), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled313 : Vector Nat 14 := #v[0, 24, 86, 44, 86, 74, 60, 6, 6, 72, 20, 2, 2, 20]
private def vertices313 : Vector code313.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code313.extra 4))⟩]
private def edges313 : List (code313.Vertex × code313.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code313.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code313.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code313.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code313.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code313.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code313.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw313 : bfsCheck 14 (adjData adj313) (witnessData witness313) = true :=
  Eq.refl true
private theorem scoresRaw313 : scoresCheck 14 2 (witnessData witness313) scaled313.toList = true :=
  Eq.refl true
private theorem marginRaw313 : marginCheck 14 (adjData adj313) scaled313.toList = true :=
  Eq.refl true
private theorem increasingRaw313 : increasing (vertices313.toList.map (vertexKey code313)) = true :=
  Eq.refl true
private theorem edgesRaw313 : ((orderedEdges code313) == edges313) = true :=
  Eq.refl true
private theorem adjRaw313 :
    ((predecessorsFrom code313 vertices313 edges313).toList == adj313.toList) = true :=
  Eq.refl true

private theorem adjChecked313 :
    (letI := codeOrder code313; indexedPredecessors code313.graph) = adj313 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code313 vertices313 increasingRaw313,
    beq_iff_eq.mp edgesRaw313]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw313)

private theorem strict313 :
    4 * codeD code313 < (Fintype.card code313.Vertex - 6) * codeC code313 :=
  MostafaFinal.strict_of_compact code313 adj313 witness313 scaled313 2
    adjChecked313.symm bfsRaw313 scoresRaw313 marginRaw313

private theorem decoded313 : decodeKey 4 [20, 288, 290, 560, 820] = some code313 := by
  have hserial : serialCode code313 = [20, 288, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code313 (by decide) (by decide +kernel)

private def code314 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 2, 1, 3].get⟩
private def adj314 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 8, 10], [10, 11, 13], [3, 9], [2, 8], [4, 7], [2, 6], [4, 5], [5, 12], [11, 13], [5, 12]]
private def witness314 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 2), (4, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 2), (3, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 2), (2, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (0, 1), (5, 1), (4, 2), (3, 1), (4, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 2), (1, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (3, 1), (4, 2), (1, 1), (0, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 2), (0, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (1, 1), (6, 1), (5, 2), (4, 1), (5, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (4, 2), (2, 2), (7, 2), (6, 4), (5, 2), (6, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (1, 1), (6, 1), (5, 2), (4, 1), (5, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled314 : Vector Nat 14 := #v[0, 48, 172, 88, 172, 122, 120, 12, 12, 144, 144, 22, 2, 22]
private def vertices314 : Vector code314.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code314.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code314.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code314.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code314.extra 4))⟩]
private def edges314 : List (code314.Vertex × code314.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code314.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code314.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code314.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code314.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code314.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code314.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code314.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code314.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code314.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code314.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw314 : bfsCheck 14 (adjData adj314) (witnessData witness314) = true :=
  Eq.refl true
private theorem scoresRaw314 : scoresCheck 14 4 (witnessData witness314) scaled314.toList = true :=
  Eq.refl true
private theorem marginRaw314 : marginCheck 14 (adjData adj314) scaled314.toList = true :=
  Eq.refl true
private theorem increasingRaw314 : increasing (vertices314.toList.map (vertexKey code314)) = true :=
  Eq.refl true
private theorem edgesRaw314 : ((orderedEdges code314) == edges314) = true :=
  Eq.refl true
private theorem adjRaw314 :
    ((predecessorsFrom code314 vertices314 edges314).toList == adj314.toList) = true :=
  Eq.refl true

private theorem adjChecked314 :
    (letI := codeOrder code314; indexedPredecessors code314.graph) = adj314 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code314 vertices314 increasingRaw314,
    beq_iff_eq.mp edgesRaw314]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw314)

private theorem strict314 :
    4 * codeD code314 < (Fintype.card code314.Vertex - 6) * codeC code314 :=
  MostafaFinal.strict_of_compact code314 adj314 witness314 scaled314 4
    adjChecked314.symm bfsRaw314 scoresRaw314 marginRaw314

private theorem decoded314 : decodeKey 4 [20, 288, 290, 561, 819] = some code314 := by
  have hserial : serialCode code314 = [20, 288, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code314 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [19, 289, 290, 561, 819],
  [19, 289, 291, 560, 819],
  [19, 290, 290, 560, 819],
  [20, 288, 290, 560, 820],
  [20, 288, 290, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code310, code311, code312, code313, code314] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded310, decoded311, decoded312, decoded313, decoded314]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict310
  · exact strict311
  · exact strict312
  · exact strict313
  · exact strict314

end ScoreK4From0310To0315
