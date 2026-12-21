/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0285To0290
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

namespace ScoreK4From0285To0290

private def code285 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 4, 1, 3].get⟩
private def adj285 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 10], [10, 11, 13], [2, 7], [6, 8], [7, 9], [4, 8], [4, 5], [5, 12], [11, 13], [5, 12]]
private def witness285 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled285 : Vector Nat 14 := #v[0, 48, 158, 88, 186, 122, 36, 14, 18, 44, 144, 22, 2, 22]
private def vertices285 : Vector code285.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code285.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code285.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code285.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code285.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code285.extra 4))⟩]
private def edges285 : List (code285.Vertex × code285.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code285.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code285.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code285.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code285.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code285.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code285.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code285.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code285.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code285.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code285.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code285.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code285.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code285.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code285.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code285.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw285 : bfsCheck 14 (adjData adj285) (witnessData witness285) = true :=
  Eq.refl true
private theorem scoresRaw285 : scoresCheck 14 4 (witnessData witness285) scaled285.toList = true :=
  Eq.refl true
private theorem marginRaw285 : marginCheck 14 (adjData adj285) scaled285.toList = true :=
  Eq.refl true
private theorem increasingRaw285 : increasing (vertices285.toList.map (vertexKey code285)) = true :=
  Eq.refl true
private theorem edgesRaw285 : ((orderedEdges code285) == edges285) = true :=
  Eq.refl true
private theorem adjRaw285 :
    ((predecessorsFrom code285 vertices285 edges285).toList == adj285.toList) = true :=
  Eq.refl true

private theorem adjChecked285 :
    (letI := codeOrder code285; indexedPredecessors code285.graph) = adj285 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code285 vertices285 increasingRaw285,
    beq_iff_eq.mp edgesRaw285]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw285)

private theorem strict285 :
    4 * codeD code285 < (Fintype.card code285.Vertex - 6) * codeC code285 :=
  MostafaFinal.strict_of_compact code285 adj285 witness285 scaled285 4
    adjChecked285.symm bfsRaw285 scoresRaw285 marginRaw285

private theorem decoded285 : decodeKey 4 [18, 288, 292, 561, 819] = some code285 := by
  have hserial : serialCode code285 = [18, 288, 292, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code285 (by decide) (by decide +kernel)

private def code286 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 5, 0, 3].get⟩
private def adj286 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 10], [4, 11, 13], [2, 7], [6, 8], [7, 9], [8, 10], [4, 9], [5, 12], [11, 13], [5, 12]]
private def witness286 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled286 : Vector Nat 14 := #v[0, 24, 82, 44, 90, 61, 26, 12, 6, 14, 28, 11, 1, 11]
private def vertices286 : Vector code286.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code286.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code286.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code286.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code286.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code286.extra 4))⟩]
private def edges286 : List (code286.Vertex × code286.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code286.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code286.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code286.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code286.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code286.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code286.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code286.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code286.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code286.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code286.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw286 : bfsCheck 14 (adjData adj286) (witnessData witness286) = true :=
  Eq.refl true
private theorem scoresRaw286 : scoresCheck 14 2 (witnessData witness286) scaled286.toList = true :=
  Eq.refl true
private theorem marginRaw286 : marginCheck 14 (adjData adj286) scaled286.toList = true :=
  Eq.refl true
private theorem increasingRaw286 : increasing (vertices286.toList.map (vertexKey code286)) = true :=
  Eq.refl true
private theorem edgesRaw286 : ((orderedEdges code286) == edges286) = true :=
  Eq.refl true
private theorem adjRaw286 :
    ((predecessorsFrom code286 vertices286 edges286).toList == adj286.toList) = true :=
  Eq.refl true

private theorem adjChecked286 :
    (letI := codeOrder code286; indexedPredecessors code286.graph) = adj286 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code286 vertices286 increasingRaw286,
    beq_iff_eq.mp edgesRaw286]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw286)

private theorem strict286 :
    4 * codeD code286 < (Fintype.card code286.Vertex - 6) * codeC code286 :=
  MostafaFinal.strict_of_compact code286 adj286 witness286 scaled286 2
    adjChecked286.symm bfsRaw286 scoresRaw286 marginRaw286

private theorem decoded286 : decodeKey 4 [18, 288, 293, 560, 819] = some code286 := by
  have hserial : serialCode code286 = [18, 288, 293, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code286 (by decide) (by decide +kernel)

private def code287 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 0, 6].get⟩
private def adj287 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 7], [2, 4], [4, 8, 13], [2, 4], [6, 9], [8, 10], [9, 11], [10, 12], [11, 13], [6, 12]]
private def witness287 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (4, 1), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled287 : Vector Nat 14 := #v[0, 24, 61, 44, 85, 32, 90, 32, 34, 20, 6, 6, 20, 34]
private def vertices287 : Vector code287.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code287.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code287.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code287.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code287.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code287.extra 4))⟩]
private def edges287 : List (code287.Vertex × code287.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code287.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code287.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code287.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code287.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code287.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code287.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code287.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code287.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw287 : bfsCheck 14 (adjData adj287) (witnessData witness287) = true :=
  Eq.refl true
private theorem scoresRaw287 : scoresCheck 14 2 (witnessData witness287) scaled287.toList = true :=
  Eq.refl true
private theorem marginRaw287 : marginCheck 14 (adjData adj287) scaled287.toList = true :=
  Eq.refl true
private theorem increasingRaw287 : increasing (vertices287.toList.map (vertexKey code287)) = true :=
  Eq.refl true
private theorem edgesRaw287 : ((orderedEdges code287) == edges287) = true :=
  Eq.refl true
private theorem adjRaw287 :
    ((predecessorsFrom code287 vertices287 edges287).toList == adj287.toList) = true :=
  Eq.refl true

private theorem adjChecked287 :
    (letI := codeOrder code287; indexedPredecessors code287.graph) = adj287 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code287 vertices287 increasingRaw287,
    beq_iff_eq.mp edgesRaw287]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw287)

private theorem strict287 :
    4 * codeD code287 < (Fintype.card code287.Vertex - 6) * codeC code287 :=
  MostafaFinal.strict_of_compact code287 adj287 witness287 scaled287 2
    adjChecked287.symm bfsRaw287 scoresRaw287 marginRaw287

private theorem decoded287 : decodeKey 4 [18, 289, 289, 560, 822] = some code287 := by
  have hserial : serialCode code287 = [18, 289, 289, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code287 (by decide) (by decide +kernel)

private def code288 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 1, 5].get⟩
private def adj288 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [8, 9, 13], [2, 4], [4, 6], [6, 10], [9, 11], [10, 12], [11, 13], [6, 12]]
private def witness288 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (7, 2), (4, 1), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 4), (9, 4), (7, 4), (8, 4), (5, 2), (6, 2), (3, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled288 : Vector Nat 14 := #v[0, 48, 122, 88, 170, 64, 168, 64, 168, 56, 24, 8, 24, 56]
private def vertices288 : Vector code288.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code288.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code288.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code288.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code288.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code288.extra 4))⟩]
private def edges288 : List (code288.Vertex × code288.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code288.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code288.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code288.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code288.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code288.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code288.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code288.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code288.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code288.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code288.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code288.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code288.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code288.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code288.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw288 : bfsCheck 14 (adjData adj288) (witnessData witness288) = true :=
  Eq.refl true
private theorem scoresRaw288 : scoresCheck 14 4 (witnessData witness288) scaled288.toList = true :=
  Eq.refl true
private theorem marginRaw288 : marginCheck 14 (adjData adj288) scaled288.toList = true :=
  Eq.refl true
private theorem increasingRaw288 : increasing (vertices288.toList.map (vertexKey code288)) = true :=
  Eq.refl true
private theorem edgesRaw288 : ((orderedEdges code288) == edges288) = true :=
  Eq.refl true
private theorem adjRaw288 :
    ((predecessorsFrom code288 vertices288 edges288).toList == adj288.toList) = true :=
  Eq.refl true

private theorem adjChecked288 :
    (letI := codeOrder code288; indexedPredecessors code288.graph) = adj288 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code288 vertices288 increasingRaw288,
    beq_iff_eq.mp edgesRaw288]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw288)

private theorem strict288 :
    4 * codeD code288 < (Fintype.card code288.Vertex - 6) * codeC code288 :=
  MostafaFinal.strict_of_compact code288 adj288 witness288 scaled288 4
    adjChecked288.symm bfsRaw288 scoresRaw288 marginRaw288

private theorem decoded288 : decodeKey 4 [18, 289, 289, 561, 821] = some code288 := by
  have hserial : serialCode code288 = [18, 289, 289, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code288 (by decide) (by decide +kernel)

private def code289 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 2, 4].get⟩
private def adj289 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [9, 10, 13], [2, 4], [4, 9], [6, 8], [6, 11], [10, 12], [11, 13], [6, 12]]
private def witness289 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (8, 2), (4, 1), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled289 : Vector Nat 14 := #v[0, 24, 61, 44, 85, 32, 74, 32, 84, 80, 20, 2, 2, 20]
private def vertices289 : Vector code289.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code289.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code289.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code289.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code289.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code289.extra 4))⟩]
private def edges289 : List (code289.Vertex × code289.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code289.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code289.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code289.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code289.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code289.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code289.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code289.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code289.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code289.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code289.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code289.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code289.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code289.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code289.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw289 : bfsCheck 14 (adjData adj289) (witnessData witness289) = true :=
  Eq.refl true
private theorem scoresRaw289 : scoresCheck 14 2 (witnessData witness289) scaled289.toList = true :=
  Eq.refl true
private theorem marginRaw289 : marginCheck 14 (adjData adj289) scaled289.toList = true :=
  Eq.refl true
private theorem increasingRaw289 : increasing (vertices289.toList.map (vertexKey code289)) = true :=
  Eq.refl true
private theorem edgesRaw289 : ((orderedEdges code289) == edges289) = true :=
  Eq.refl true
private theorem adjRaw289 :
    ((predecessorsFrom code289 vertices289 edges289).toList == adj289.toList) = true :=
  Eq.refl true

private theorem adjChecked289 :
    (letI := codeOrder code289; indexedPredecessors code289.graph) = adj289 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code289 vertices289 increasingRaw289,
    beq_iff_eq.mp edgesRaw289]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw289)

private theorem strict289 :
    4 * codeD code289 < (Fintype.card code289.Vertex - 6) * codeC code289 :=
  MostafaFinal.strict_of_compact code289 adj289 witness289 scaled289 2
    adjChecked289.symm bfsRaw289 scoresRaw289 marginRaw289

private theorem decoded289 : decodeKey 4 [18, 289, 289, 562, 820] = some code289 := by
  have hserial : serialCode code289 = [18, 289, 289, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code289 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 288, 292, 561, 819],
  [18, 288, 293, 560, 819],
  [18, 289, 289, 560, 822],
  [18, 289, 289, 561, 821],
  [18, 289, 289, 562, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code285, code286, code287, code288, code289] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded285, decoded286, decoded287, decoded288, decoded289]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict285
  · exact strict286
  · exact strict287
  · exact strict288
  · exact strict289

end ScoreK4From0285To0290
