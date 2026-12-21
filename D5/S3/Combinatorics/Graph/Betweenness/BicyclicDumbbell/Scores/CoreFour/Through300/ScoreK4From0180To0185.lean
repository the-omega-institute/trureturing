/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0180To0185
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

namespace ScoreK4From0180To0185

private def code180 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 0, 4].get⟩
private def adj180 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 8], [2, 4], [4, 9, 12], [2, 3], [2, 4], [6, 10], [9, 11], [10, 12], [6, 11]]
private def witness180 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (7, 2), (3, 1), (5, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (6, 2), (2, 1), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (5, 2), (1, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled180 : Vector Nat 13 := #v[0, 22, 65, 40, 71, 30, 66, 54, 30, 18, 2, 2, 18]
private def vertices180 : Vector code180.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code180.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code180.extra 4))⟩]
private def edges180 : List (code180.Vertex × code180.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code180.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code180.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code180.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code180.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code180.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code180.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code180.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code180.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code180.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw180 : bfsCheck 13 (adjData adj180) (witnessData witness180) = true :=
  Eq.refl true
private theorem scoresRaw180 : scoresCheck 13 2 (witnessData witness180) scaled180.toList = true :=
  Eq.refl true
private theorem marginRaw180 : marginCheck 13 (adjData adj180) scaled180.toList = true :=
  Eq.refl true
private theorem increasingRaw180 : increasing (vertices180.toList.map (vertexKey code180)) = true :=
  Eq.refl true
private theorem edgesRaw180 : ((orderedEdges code180) == edges180) = true :=
  Eq.refl true
private theorem adjRaw180 :
    ((predecessorsFrom code180 vertices180 edges180).toList == adj180.toList) = true :=
  Eq.refl true

private theorem adjChecked180 :
    (letI := codeOrder code180; indexedPredecessors code180.graph) = adj180 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code180 vertices180 increasingRaw180,
    beq_iff_eq.mp edgesRaw180]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw180)

private theorem strict180 :
    4 * codeD code180 < (Fintype.card code180.Vertex - 6) * codeC code180 :=
  MostafaFinal.strict_of_compact code180 adj180 witness180 scaled180 2
    adjChecked180.symm bfsRaw180 scoresRaw180 marginRaw180

private theorem decoded180 : decodeKey 4 [19, 289, 289, 560, 820] = some code180 := by
  have hserial : serialCode code180 = [19, 289, 289, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code180 (by decide) (by decide +kernel)

private def code181 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 1, 3].get⟩
private def adj181 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 8, 9], [2, 4], [9, 10, 12], [2, 3], [2, 4], [4, 6], [6, 11], [10, 12], [6, 11]]
private def witness181 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (8, 2), (3, 1), (5, 1), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (7, 2), (2, 1), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 2), (1, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (6, 2), (1, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (0, 1), (5, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (3, 1), (2, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (1, 1), (6, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (6, 4), (8, 4), (4, 2), (5, 2), (2, 2), (7, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (1, 1), (6, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled181 : Vector Nat 13 := #v[0, 44, 130, 80, 142, 60, 110, 108, 60, 128, 20, 2, 20]
private def vertices181 : Vector code181.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code181.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code181.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code181.extra 4))⟩]
private def edges181 : List (code181.Vertex × code181.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code181.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code181.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code181.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code181.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code181.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code181.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code181.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code181.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code181.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw181 : bfsCheck 13 (adjData adj181) (witnessData witness181) = true :=
  Eq.refl true
private theorem scoresRaw181 : scoresCheck 13 4 (witnessData witness181) scaled181.toList = true :=
  Eq.refl true
private theorem marginRaw181 : marginCheck 13 (adjData adj181) scaled181.toList = true :=
  Eq.refl true
private theorem increasingRaw181 : increasing (vertices181.toList.map (vertexKey code181)) = true :=
  Eq.refl true
private theorem edgesRaw181 : ((orderedEdges code181) == edges181) = true :=
  Eq.refl true
private theorem adjRaw181 :
    ((predecessorsFrom code181 vertices181 edges181).toList == adj181.toList) = true :=
  Eq.refl true

private theorem adjChecked181 :
    (letI := codeOrder code181; indexedPredecessors code181.graph) = adj181 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code181 vertices181 increasingRaw181,
    beq_iff_eq.mp edgesRaw181]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw181)

private theorem strict181 :
    4 * codeD code181 < (Fintype.card code181.Vertex - 6) * codeC code181 :=
  MostafaFinal.strict_of_compact code181 adj181 witness181 scaled181 4
    adjChecked181.symm bfsRaw181 scoresRaw181 marginRaw181

private theorem decoded181 : decodeKey 4 [19, 289, 289, 561, 819] = some code181 := by
  have hserial : serialCode code181 = [19, 289, 289, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code181 (by decide) (by decide +kernel)

private def code182 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 2, 0, 3].get⟩
private def adj182 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 10, 12], [2, 3], [2, 9], [4, 8], [6, 11], [10, 12], [6, 11]]
private def witness182 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 2), (4, 2), (2, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled182 : Vector Nat 13 := #v[0, 22, 66, 40, 66, 50, 55, 54, 10, 10, 10, 1, 10]
private def vertices182 : Vector code182.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code182.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code182.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code182.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code182.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code182.extra 4))⟩]
private def edges182 : List (code182.Vertex × code182.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code182.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code182.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code182.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code182.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code182.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code182.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code182.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code182.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code182.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code182.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code182.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code182.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code182.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw182 : bfsCheck 13 (adjData adj182) (witnessData witness182) = true :=
  Eq.refl true
private theorem scoresRaw182 : scoresCheck 13 2 (witnessData witness182) scaled182.toList = true :=
  Eq.refl true
private theorem marginRaw182 : marginCheck 13 (adjData adj182) scaled182.toList = true :=
  Eq.refl true
private theorem increasingRaw182 : increasing (vertices182.toList.map (vertexKey code182)) = true :=
  Eq.refl true
private theorem edgesRaw182 : ((orderedEdges code182) == edges182) = true :=
  Eq.refl true
private theorem adjRaw182 :
    ((predecessorsFrom code182 vertices182 edges182).toList == adj182.toList) = true :=
  Eq.refl true

private theorem adjChecked182 :
    (letI := codeOrder code182; indexedPredecessors code182.graph) = adj182 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code182 vertices182 increasingRaw182,
    beq_iff_eq.mp edgesRaw182]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw182)

private theorem strict182 :
    4 * codeD code182 < (Fintype.card code182.Vertex - 6) * codeC code182 :=
  MostafaFinal.strict_of_compact code182 adj182 witness182 scaled182 2
    adjChecked182.symm bfsRaw182 scoresRaw182 marginRaw182

private theorem decoded182 : decodeKey 4 [19, 289, 290, 560, 819] = some code182 := by
  have hserial : serialCode code182 = [19, 289, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code182 (by decide) (by decide +kernel)

private def code183 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 2, 0, 3].get⟩
private def adj183 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 8], [4, 10, 12], [3, 9], [2, 8], [4, 7], [2, 6], [5, 11], [10, 12], [5, 11]]
private def witness183 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 2), (4, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 2), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (2, 1), (4, 2), (1, 1), (0, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 2), (2, 2), (6, 2), (5, 4), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled183 : Vector Nat 13 := #v[0, 44, 150, 80, 140, 110, 108, 12, 10, 128, 20, 2, 20]
private def vertices183 : Vector code183.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code183.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code183.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code183.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code183.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code183.extra 4))⟩]
private def edges183 : List (code183.Vertex × code183.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code183.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code183.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code183.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code183.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code183.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code183.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code183.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code183.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code183.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code183.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code183.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code183.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code183.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw183 : bfsCheck 13 (adjData adj183) (witnessData witness183) = true :=
  Eq.refl true
private theorem scoresRaw183 : scoresCheck 13 4 (witnessData witness183) scaled183.toList = true :=
  Eq.refl true
private theorem marginRaw183 : marginCheck 13 (adjData adj183) scaled183.toList = true :=
  Eq.refl true
private theorem increasingRaw183 : increasing (vertices183.toList.map (vertexKey code183)) = true :=
  Eq.refl true
private theorem edgesRaw183 : ((orderedEdges code183) == edges183) = true :=
  Eq.refl true
private theorem adjRaw183 :
    ((predecessorsFrom code183 vertices183 edges183).toList == adj183.toList) = true :=
  Eq.refl true

private theorem adjChecked183 :
    (letI := codeOrder code183; indexedPredecessors code183.graph) = adj183 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code183 vertices183 increasingRaw183,
    beq_iff_eq.mp edgesRaw183]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw183)

private theorem strict183 :
    4 * codeD code183 < (Fintype.card code183.Vertex - 6) * codeC code183 :=
  MostafaFinal.strict_of_compact code183 adj183 witness183 scaled183 4
    adjChecked183.symm bfsRaw183 scoresRaw183 marginRaw183

private theorem decoded183 : decodeKey 4 [20, 288, 290, 560, 819] = some code183 := by
  have hserial : serialCode code183 = [20, 288, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code183 (by decide) (by decide +kernel)

private def code184 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 1, 1, 0, 3].get⟩
private def adj184 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 6, 8], [2, 4], [4, 10, 12], [3, 9], [2, 4], [2, 7], [6, 11], [10, 12], [6, 11]]
private def witness184 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 2), (6, 1), (8, 2), (3, 1), (6, 1), (4, 1), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (5, 1), (7, 2), (2, 1), (5, 1), (3, 1), (8, 2), (9, 4), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (6, 2), (1, 1), (4, 1), (2, 1), (7, 2), (8, 4), (7, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (0, 1), (1, 1), (1, 1), (4, 2), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (0, 1), (5, 2), (2, 1), (4, 2), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (0, 1), (3, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 2), (1, 1), (2, 1), (0, 1), (5, 2), (6, 4), (5, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (5, 2), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (5, 4), (8, 4), (3, 2), (4, 2), (2, 2), (7, 4), (4, 2), (6, 4), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (5, 2), (2, 2), (1, 1), (0, 1)]]
private def scaled184 : Vector Nat 13 := #v[0, 44, 142, 80, 130, 60, 110, 108, 60, 128, 20, 2, 20]
private def vertices184 : Vector code184.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code184.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code184.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code184.extra 4))⟩]
private def edges184 : List (code184.Vertex × code184.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code184.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code184.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code184.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code184.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code184.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code184.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code184.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code184.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code184.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw184 : bfsCheck 13 (adjData adj184) (witnessData witness184) = true :=
  Eq.refl true
private theorem scoresRaw184 : scoresCheck 13 4 (witnessData witness184) scaled184.toList = true :=
  Eq.refl true
private theorem marginRaw184 : marginCheck 13 (adjData adj184) scaled184.toList = true :=
  Eq.refl true
private theorem increasingRaw184 : increasing (vertices184.toList.map (vertexKey code184)) = true :=
  Eq.refl true
private theorem edgesRaw184 : ((orderedEdges code184) == edges184) = true :=
  Eq.refl true
private theorem adjRaw184 :
    ((predecessorsFrom code184 vertices184 edges184).toList == adj184.toList) = true :=
  Eq.refl true

private theorem adjChecked184 :
    (letI := codeOrder code184; indexedPredecessors code184.graph) = adj184 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code184 vertices184 increasingRaw184,
    beq_iff_eq.mp edgesRaw184]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw184)

private theorem strict184 :
    4 * codeD code184 < (Fintype.card code184.Vertex - 6) * codeC code184 :=
  MostafaFinal.strict_of_compact code184 adj184 witness184 scaled184 4
    adjChecked184.symm bfsRaw184 scoresRaw184 marginRaw184

private theorem decoded184 : decodeKey 4 [20, 289, 289, 560, 819] = some code184 := by
  have hserial : serialCode code184 = [20, 289, 289, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code184 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [19, 289, 289, 560, 820],
  [19, 289, 289, 561, 819],
  [19, 289, 290, 560, 819],
  [20, 288, 290, 560, 819],
  [20, 289, 289, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code180, code181, code182, code183, code184] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded180, decoded181, decoded182, decoded183, decoded184]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict180
  · exact strict181
  · exact strict182
  · exact strict183
  · exact strict184

end ScoreK4From0180To0185
