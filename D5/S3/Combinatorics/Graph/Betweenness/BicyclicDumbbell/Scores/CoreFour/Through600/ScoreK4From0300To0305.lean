/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0300To0305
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

namespace ScoreK4From0300To0305

private def code300 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 0, 5].get⟩
private def adj300 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 9, 13], [2, 3], [2, 8], [4, 7], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness300 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 2), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (3, 2), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 2), (3, 2), (6, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled300 : Vector Nat 14 := #v[0, 48, 158, 88, 178, 168, 120, 10, 14, 56, 24, 8, 24, 56]
private def vertices300 : Vector code300.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code300.extra 4))⟩]
private def edges300 : List (code300.Vertex × code300.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code300.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code300.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code300.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code300.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code300.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code300.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code300.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code300.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code300.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code300.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw300 : bfsCheck 14 (adjData adj300) (witnessData witness300) = true :=
  Eq.refl true
private theorem scoresRaw300 : scoresCheck 14 4 (witnessData witness300) scaled300.toList = true :=
  Eq.refl true
private theorem marginRaw300 : marginCheck 14 (adjData adj300) scaled300.toList = true :=
  Eq.refl true
private theorem increasingRaw300 : increasing (vertices300.toList.map (vertexKey code300)) = true :=
  Eq.refl true
private theorem edgesRaw300 : ((orderedEdges code300) == edges300) = true :=
  Eq.refl true
private theorem adjRaw300 :
    ((predecessorsFrom code300 vertices300 edges300).toList == adj300.toList) = true :=
  Eq.refl true

private theorem adjChecked300 :
    (letI := codeOrder code300; indexedPredecessors code300.graph) = adj300 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code300 vertices300 increasingRaw300,
    beq_iff_eq.mp edgesRaw300]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw300)

private theorem strict300 :
    4 * codeD code300 < (Fintype.card code300.Vertex - 6) * codeC code300 :=
  MostafaFinal.strict_of_compact code300 adj300 witness300 scaled300 4
    adjChecked300.symm bfsRaw300 scoresRaw300 marginRaw300

private theorem decoded300 : decodeKey 4 [19, 288, 290, 560, 821] = some code300 := by
  have hserial : serialCode code300 = [19, 288, 290, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code300 (by decide) (by decide +kernel)

private def code301 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 1, 4].get⟩
private def adj301 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [9, 10, 13], [2, 3], [2, 8], [4, 7], [4, 5], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness301 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 2), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (4, 2), (2, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 1), (3, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (2, 1), (6, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (2, 1), (6, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled301 : Vector Nat 14 := #v[0, 24, 79, 44, 89, 74, 60, 5, 7, 80, 20, 2, 2, 20]
private def vertices301 : Vector code301.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code301.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code301.extra 4))⟩]
private def edges301 : List (code301.Vertex × code301.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code301.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code301.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code301.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code301.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code301.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code301.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code301.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code301.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code301.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code301.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code301.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw301 : bfsCheck 14 (adjData adj301) (witnessData witness301) = true :=
  Eq.refl true
private theorem scoresRaw301 : scoresCheck 14 2 (witnessData witness301) scaled301.toList = true :=
  Eq.refl true
private theorem marginRaw301 : marginCheck 14 (adjData adj301) scaled301.toList = true :=
  Eq.refl true
private theorem increasingRaw301 : increasing (vertices301.toList.map (vertexKey code301)) = true :=
  Eq.refl true
private theorem edgesRaw301 : ((orderedEdges code301) == edges301) = true :=
  Eq.refl true
private theorem adjRaw301 :
    ((predecessorsFrom code301 vertices301 edges301).toList == adj301.toList) = true :=
  Eq.refl true

private theorem adjChecked301 :
    (letI := codeOrder code301; indexedPredecessors code301.graph) = adj301 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code301 vertices301 increasingRaw301,
    beq_iff_eq.mp edgesRaw301]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw301)

private theorem strict301 :
    4 * codeD code301 < (Fintype.card code301.Vertex - 6) * codeC code301 :=
  MostafaFinal.strict_of_compact code301 adj301 witness301 scaled301 2
    adjChecked301.symm bfsRaw301 scoresRaw301 marginRaw301

private theorem decoded301 : decodeKey 4 [19, 288, 290, 561, 820] = some code301 := by
  have hserial : serialCode code301 = [19, 288, 290, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code301 (by decide) (by decide +kernel)

private def code302 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 2, 3].get⟩
private def adj302 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [10, 11, 13], [2, 3], [2, 8], [4, 7], [4, 10], [5, 9], [5, 12], [11, 13], [5, 12]]
private def witness302 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (8, 1), (3, 1), (5, 1), (6, 2), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (7, 1), (2, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (6, 1), (1, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (0, 1), (5, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (5, 1), (0, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (5, 2), (2, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (4, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (1, 1), (6, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (5, 2), (2, 2), (7, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (1, 1), (6, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled302 : Vector Nat 14 := #v[0, 48, 158, 88, 178, 122, 120, 10, 14, 160, 144, 22, 2, 22]
private def vertices302 : Vector code302.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code302.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code302.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code302.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code302.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code302.extra 4))⟩]
private def edges302 : List (code302.Vertex × code302.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code302.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code302.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code302.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code302.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code302.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code302.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code302.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code302.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code302.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code302.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code302.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code302.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code302.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code302.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code302.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw302 : bfsCheck 14 (adjData adj302) (witnessData witness302) = true :=
  Eq.refl true
private theorem scoresRaw302 : scoresCheck 14 4 (witnessData witness302) scaled302.toList = true :=
  Eq.refl true
private theorem marginRaw302 : marginCheck 14 (adjData adj302) scaled302.toList = true :=
  Eq.refl true
private theorem increasingRaw302 : increasing (vertices302.toList.map (vertexKey code302)) = true :=
  Eq.refl true
private theorem edgesRaw302 : ((orderedEdges code302) == edges302) = true :=
  Eq.refl true
private theorem adjRaw302 :
    ((predecessorsFrom code302 vertices302 edges302).toList == adj302.toList) = true :=
  Eq.refl true

private theorem adjChecked302 :
    (letI := codeOrder code302; indexedPredecessors code302.graph) = adj302 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code302 vertices302 increasingRaw302,
    beq_iff_eq.mp edgesRaw302]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw302)

private theorem strict302 :
    4 * codeD code302 < (Fintype.card code302.Vertex - 6) * codeC code302 :=
  MostafaFinal.strict_of_compact code302 adj302 witness302 scaled302 4
    adjChecked302.symm bfsRaw302 scoresRaw302 marginRaw302

private theorem decoded302 : decodeKey 4 [19, 288, 290, 562, 819] = some code302 := by
  have hserial : serialCode code302 = [19, 288, 290, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code302 (by decide) (by decide +kernel)

private def code303 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 3, 0, 4].get⟩
private def adj303 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 10, 13], [2, 3], [2, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness303 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled303 : Vector Nat 14 := #v[0, 12, 42, 22, 45, 37, 30, 5, 1, 6, 10, 1, 1, 10]
private def vertices303 : Vector code303.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code303.extra 4))⟩]
private def edges303 : List (code303.Vertex × code303.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code303.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code303.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code303.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code303.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code303.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code303.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code303.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code303.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code303.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code303.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw303 : bfsCheck 14 (adjData adj303) (witnessData witness303) = true :=
  Eq.refl true
private theorem scoresRaw303 : scoresCheck 14 1 (witnessData witness303) scaled303.toList = true :=
  Eq.refl true
private theorem marginRaw303 : marginCheck 14 (adjData adj303) scaled303.toList = true :=
  Eq.refl true
private theorem increasingRaw303 : increasing (vertices303.toList.map (vertexKey code303)) = true :=
  Eq.refl true
private theorem edgesRaw303 : ((orderedEdges code303) == edges303) = true :=
  Eq.refl true
private theorem adjRaw303 :
    ((predecessorsFrom code303 vertices303 edges303).toList == adj303.toList) = true :=
  Eq.refl true

private theorem adjChecked303 :
    (letI := codeOrder code303; indexedPredecessors code303.graph) = adj303 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code303 vertices303 increasingRaw303,
    beq_iff_eq.mp edgesRaw303]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw303)

private theorem strict303 :
    4 * codeD code303 < (Fintype.card code303.Vertex - 6) * codeC code303 :=
  MostafaFinal.strict_of_compact code303 adj303 witness303 scaled303 1
    adjChecked303.symm bfsRaw303 scoresRaw303 marginRaw303

private theorem decoded303 : decodeKey 4 [19, 288, 291, 560, 820] = some code303 := by
  have hserial : serialCode code303 = [19, 288, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code303 (by decide) (by decide +kernel)

private def code304 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 3, 1, 3].get⟩
private def adj304 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 10], [10, 11, 13], [2, 3], [2, 8], [7, 9], [4, 8], [4, 5], [5, 12], [11, 13], [5, 12]]
private def witness304 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 2), (2, 2), (6, 2), (6, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled304 : Vector Nat 14 := #v[0, 24, 84, 44, 90, 61, 60, 10, 2, 12, 72, 11, 1, 11]
private def vertices304 : Vector code304.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code304.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code304.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code304.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code304.extra 4))⟩]
private def edges304 : List (code304.Vertex × code304.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code304.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code304.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code304.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code304.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code304.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code304.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code304.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code304.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code304.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code304.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code304.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code304.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code304.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code304.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw304 : bfsCheck 14 (adjData adj304) (witnessData witness304) = true :=
  Eq.refl true
private theorem scoresRaw304 : scoresCheck 14 2 (witnessData witness304) scaled304.toList = true :=
  Eq.refl true
private theorem marginRaw304 : marginCheck 14 (adjData adj304) scaled304.toList = true :=
  Eq.refl true
private theorem increasingRaw304 : increasing (vertices304.toList.map (vertexKey code304)) = true :=
  Eq.refl true
private theorem edgesRaw304 : ((orderedEdges code304) == edges304) = true :=
  Eq.refl true
private theorem adjRaw304 :
    ((predecessorsFrom code304 vertices304 edges304).toList == adj304.toList) = true :=
  Eq.refl true

private theorem adjChecked304 :
    (letI := codeOrder code304; indexedPredecessors code304.graph) = adj304 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code304 vertices304 increasingRaw304,
    beq_iff_eq.mp edgesRaw304]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw304)

private theorem strict304 :
    4 * codeD code304 < (Fintype.card code304.Vertex - 6) * codeC code304 :=
  MostafaFinal.strict_of_compact code304 adj304 witness304 scaled304 2
    adjChecked304.symm bfsRaw304 scoresRaw304 marginRaw304

private theorem decoded304 : decodeKey 4 [19, 288, 291, 561, 819] = some code304 := by
  have hserial : serialCode code304 = [19, 288, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code304 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [19, 288, 290, 560, 821],
  [19, 288, 290, 561, 820],
  [19, 288, 290, 562, 819],
  [19, 288, 291, 560, 820],
  [19, 288, 291, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code300, code301, code302, code303, code304] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded300, decoded301, decoded302, decoded303, decoded304]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict300
  · exact strict301
  · exact strict302
  · exact strict303
  · exact strict304

end ScoreK4From0300To0305
