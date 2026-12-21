/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0290To0295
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

namespace ScoreK4From0290To0295

private def code290 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 3, 3].get⟩
private def adj290 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [10, 11, 13], [2, 4], [4, 9], [8, 10], [6, 9], [6, 12], [11, 13], [6, 12]]
private def witness290 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (9, 2), (4, 1), (6, 2), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (8, 2), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (8, 4), (9, 4), (6, 2), (7, 2), (2, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled290 : Vector Nat 14 := #v[0, 48, 122, 88, 170, 64, 122, 64, 168, 160, 144, 22, 2, 22]
private def vertices290 : Vector code290.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code290.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code290.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code290.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code290.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code290.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code290.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code290.extra 4))⟩]
private def edges290 : List (code290.Vertex × code290.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code290.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code290.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code290.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code290.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code290.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code290.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code290.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code290.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code290.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code290.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code290.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code290.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code290.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code290.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code290.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code290.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code290.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw290 : bfsCheck 14 (adjData adj290) (witnessData witness290) = true :=
  Eq.refl true
private theorem scoresRaw290 : scoresCheck 14 4 (witnessData witness290) scaled290.toList = true :=
  Eq.refl true
private theorem marginRaw290 : marginCheck 14 (adjData adj290) scaled290.toList = true :=
  Eq.refl true
private theorem increasingRaw290 : increasing (vertices290.toList.map (vertexKey code290)) = true :=
  Eq.refl true
private theorem edgesRaw290 : ((orderedEdges code290) == edges290) = true :=
  Eq.refl true
private theorem adjRaw290 :
    ((predecessorsFrom code290 vertices290 edges290).toList == adj290.toList) = true :=
  Eq.refl true

private theorem adjChecked290 :
    (letI := codeOrder code290; indexedPredecessors code290.graph) = adj290 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code290 vertices290 increasingRaw290,
    beq_iff_eq.mp edgesRaw290]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw290)

private theorem strict290 :
    4 * codeD code290 < (Fintype.card code290.Vertex - 6) * codeC code290 :=
  MostafaFinal.strict_of_compact code290 adj290 witness290 scaled290 4
    adjChecked290.symm bfsRaw290 scoresRaw290 marginRaw290

private theorem decoded290 : decodeKey 4 [18, 289, 289, 563, 819] = some code290 := by
  have hserial : serialCode code290 = [18, 289, 289, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code290 (by decide) (by decide +kernel)

private def code291 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 0, 5].get⟩
private def adj291 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 9, 13], [2, 8], [4, 7], [6, 10], [9, 11], [10, 12], [11, 13], [6, 12]]
private def witness291 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 2), (5, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled291 : Vector Nat 14 := #v[0, 24, 62, 44, 86, 56, 84, 8, 14, 28, 12, 4, 12, 28]
private def vertices291 : Vector code291.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code291.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code291.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code291.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code291.extra 4))⟩]
private def edges291 : List (code291.Vertex × code291.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code291.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code291.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code291.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code291.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code291.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code291.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code291.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code291.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code291.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code291.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code291.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code291.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code291.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw291 : bfsCheck 14 (adjData adj291) (witnessData witness291) = true :=
  Eq.refl true
private theorem scoresRaw291 : scoresCheck 14 2 (witnessData witness291) scaled291.toList = true :=
  Eq.refl true
private theorem marginRaw291 : marginCheck 14 (adjData adj291) scaled291.toList = true :=
  Eq.refl true
private theorem increasingRaw291 : increasing (vertices291.toList.map (vertexKey code291)) = true :=
  Eq.refl true
private theorem edgesRaw291 : ((orderedEdges code291) == edges291) = true :=
  Eq.refl true
private theorem adjRaw291 :
    ((predecessorsFrom code291 vertices291 edges291).toList == adj291.toList) = true :=
  Eq.refl true

private theorem adjChecked291 :
    (letI := codeOrder code291; indexedPredecessors code291.graph) = adj291 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code291 vertices291 increasingRaw291,
    beq_iff_eq.mp edgesRaw291]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw291)

private theorem strict291 :
    4 * codeD code291 < (Fintype.card code291.Vertex - 6) * codeC code291 :=
  MostafaFinal.strict_of_compact code291 adj291 witness291 scaled291 2
    adjChecked291.symm bfsRaw291 scoresRaw291 marginRaw291

private theorem decoded291 : decodeKey 4 [18, 289, 290, 560, 821] = some code291 := by
  have hserial : serialCode code291 = [18, 289, 290, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code291 (by decide) (by decide +kernel)

private def code292 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 1, 4].get⟩
private def adj292 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [9, 10, 13], [2, 8], [4, 7], [4, 6], [6, 11], [10, 12], [11, 13], [6, 12]]
private def witness292 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled292 : Vector Nat 14 := #v[0, 12, 31, 22, 43, 28, 37, 4, 7, 40, 10, 1, 1, 10]
private def vertices292 : Vector code292.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code292.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code292.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code292.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code292.extra 4))⟩]
private def edges292 : List (code292.Vertex × code292.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code292.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code292.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code292.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code292.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code292.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code292.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code292.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code292.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code292.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code292.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code292.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code292.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code292.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw292 : bfsCheck 14 (adjData adj292) (witnessData witness292) = true :=
  Eq.refl true
private theorem scoresRaw292 : scoresCheck 14 1 (witnessData witness292) scaled292.toList = true :=
  Eq.refl true
private theorem marginRaw292 : marginCheck 14 (adjData adj292) scaled292.toList = true :=
  Eq.refl true
private theorem increasingRaw292 : increasing (vertices292.toList.map (vertexKey code292)) = true :=
  Eq.refl true
private theorem edgesRaw292 : ((orderedEdges code292) == edges292) = true :=
  Eq.refl true
private theorem adjRaw292 :
    ((predecessorsFrom code292 vertices292 edges292).toList == adj292.toList) = true :=
  Eq.refl true

private theorem adjChecked292 :
    (letI := codeOrder code292; indexedPredecessors code292.graph) = adj292 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code292 vertices292 increasingRaw292,
    beq_iff_eq.mp edgesRaw292]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw292)

private theorem strict292 :
    4 * codeD code292 < (Fintype.card code292.Vertex - 6) * codeC code292 :=
  MostafaFinal.strict_of_compact code292 adj292 witness292 scaled292 1
    adjChecked292.symm bfsRaw292 scoresRaw292 marginRaw292

private theorem decoded292 : decodeKey 4 [18, 289, 290, 561, 820] = some code292 := by
  have hserial : serialCode code292 = [18, 289, 290, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code292 (by decide) (by decide +kernel)

private def code293 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 2, 3].get⟩
private def adj293 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [10, 11, 13], [2, 8], [4, 7], [4, 10], [6, 9], [6, 12], [11, 13], [6, 12]]
private def witness293 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (8, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 2), (6, 2), (2, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled293 : Vector Nat 14 := #v[0, 24, 62, 44, 86, 56, 61, 8, 14, 80, 72, 11, 1, 11]
private def vertices293 : Vector code293.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code293.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code293.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code293.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code293.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code293.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code293.extra 4))⟩]
private def edges293 : List (code293.Vertex × code293.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code293.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code293.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code293.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code293.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code293.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code293.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code293.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code293.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code293.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code293.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code293.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code293.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code293.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code293.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code293.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code293.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw293 : bfsCheck 14 (adjData adj293) (witnessData witness293) = true :=
  Eq.refl true
private theorem scoresRaw293 : scoresCheck 14 2 (witnessData witness293) scaled293.toList = true :=
  Eq.refl true
private theorem marginRaw293 : marginCheck 14 (adjData adj293) scaled293.toList = true :=
  Eq.refl true
private theorem increasingRaw293 : increasing (vertices293.toList.map (vertexKey code293)) = true :=
  Eq.refl true
private theorem edgesRaw293 : ((orderedEdges code293) == edges293) = true :=
  Eq.refl true
private theorem adjRaw293 :
    ((predecessorsFrom code293 vertices293 edges293).toList == adj293.toList) = true :=
  Eq.refl true

private theorem adjChecked293 :
    (letI := codeOrder code293; indexedPredecessors code293.graph) = adj293 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code293 vertices293 increasingRaw293,
    beq_iff_eq.mp edgesRaw293]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw293)

private theorem strict293 :
    4 * codeD code293 < (Fintype.card code293.Vertex - 6) * codeC code293 :=
  MostafaFinal.strict_of_compact code293 adj293 witness293 scaled293 2
    adjChecked293.symm bfsRaw293 scoresRaw293 marginRaw293

private theorem decoded293 : decodeKey 4 [18, 289, 290, 562, 819] = some code293 := by
  have hserial : serialCode code293 = [18, 289, 290, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code293 (by decide) (by decide +kernel)

private def code294 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 3, 0, 4].get⟩
private def adj294 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 10, 13], [2, 8], [7, 9], [4, 8], [6, 11], [10, 12], [11, 13], [6, 12]]
private def witness294 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled294 : Vector Nat 14 := #v[0, 24, 69, 44, 87, 58, 74, 13, 12, 19, 20, 2, 2, 20]
private def vertices294 : Vector code294.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code294.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code294.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code294.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code294.extra 4))⟩]
private def edges294 : List (code294.Vertex × code294.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code294.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code294.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code294.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code294.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code294.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code294.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code294.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code294.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code294.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code294.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code294.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code294.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code294.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw294 : bfsCheck 14 (adjData adj294) (witnessData witness294) = true :=
  Eq.refl true
private theorem scoresRaw294 : scoresCheck 14 2 (witnessData witness294) scaled294.toList = true :=
  Eq.refl true
private theorem marginRaw294 : marginCheck 14 (adjData adj294) scaled294.toList = true :=
  Eq.refl true
private theorem increasingRaw294 : increasing (vertices294.toList.map (vertexKey code294)) = true :=
  Eq.refl true
private theorem edgesRaw294 : ((orderedEdges code294) == edges294) = true :=
  Eq.refl true
private theorem adjRaw294 :
    ((predecessorsFrom code294 vertices294 edges294).toList == adj294.toList) = true :=
  Eq.refl true

private theorem adjChecked294 :
    (letI := codeOrder code294; indexedPredecessors code294.graph) = adj294 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code294 vertices294 increasingRaw294,
    beq_iff_eq.mp edgesRaw294]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw294)

private theorem strict294 :
    4 * codeD code294 < (Fintype.card code294.Vertex - 6) * codeC code294 :=
  MostafaFinal.strict_of_compact code294 adj294 witness294 scaled294 2
    adjChecked294.symm bfsRaw294 scoresRaw294 marginRaw294

private theorem decoded294 : decodeKey 4 [18, 289, 291, 560, 820] = some code294 := by
  have hserial : serialCode code294 = [18, 289, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code294 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 289, 289, 563, 819],
  [18, 289, 290, 560, 821],
  [18, 289, 290, 561, 820],
  [18, 289, 290, 562, 819],
  [18, 289, 291, 560, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code290, code291, code292, code293, code294] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded290, decoded291, decoded292, decoded293, decoded294]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict290
  · exact strict291
  · exact strict292
  · exact strict293
  · exact strict294

end ScoreK4From0290To0295
