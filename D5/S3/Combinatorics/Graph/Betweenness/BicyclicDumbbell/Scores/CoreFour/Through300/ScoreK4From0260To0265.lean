/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0260To0265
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

namespace ScoreK4From0260To0265

private def code260 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 0, 6].get⟩
private def adj260 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 8, 13], [2, 7], [3, 6], [5, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness260 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled260 : Vector Nat 14 := #v[0, 12, 23, 43, 24, 45, 3, 8, 17, 10, 3, 3, 10, 17]
private def vertices260 : Vector code260.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code260.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code260.extra 4))⟩]
private def edges260 : List (code260.Vertex × code260.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code260.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code260.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code260.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw260 : bfsCheck 14 (adjData adj260) (witnessData witness260) = true :=
  Eq.refl true
private theorem scoresRaw260 : scoresCheck 14 1 (witnessData witness260) scaled260.toList = true :=
  Eq.refl true
private theorem marginRaw260 : marginCheck 14 (adjData adj260) scaled260.toList = true :=
  Eq.refl true
private theorem increasingRaw260 : increasing (vertices260.toList.map (vertexKey code260)) = true :=
  Eq.refl true
private theorem edgesRaw260 : ((orderedEdges code260) == edges260) = true :=
  Eq.refl true
private theorem adjRaw260 :
    ((predecessorsFrom code260 vertices260 edges260).toList == adj260.toList) = true :=
  Eq.refl true

private theorem adjChecked260 :
    (letI := codeOrder code260; indexedPredecessors code260.graph) = adj260 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code260 vertices260 increasingRaw260,
    beq_iff_eq.mp edgesRaw260]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw260)

private theorem strict260 :
    4 * codeD code260 < (Fintype.card code260.Vertex - 6) * codeC code260 :=
  MostafaFinal.strict_of_compact code260 adj260 witness260 scaled260 1
    adjChecked260.symm bfsRaw260 scoresRaw260 marginRaw260

private theorem decoded260 : decodeKey 4 [17, 289, 290, 560, 822] = some code260 := by
  have hserial : serialCode code260 = [17, 289, 290, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code260 (by decide) (by decide +kernel)

private def code261 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 1, 5].get⟩
private def adj261 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [8, 9, 13], [2, 7], [3, 6], [3, 5], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness261 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled261 : Vector Nat 14 := #v[0, 24, 46, 86, 48, 84, 6, 16, 84, 28, 12, 4, 12, 28]
private def vertices261 : Vector code261.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code261.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code261.extra 4))⟩]
private def edges261 : List (code261.Vertex × code261.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code261.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code261.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code261.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code261.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code261.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code261.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code261.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw261 : bfsCheck 14 (adjData adj261) (witnessData witness261) = true :=
  Eq.refl true
private theorem scoresRaw261 : scoresCheck 14 2 (witnessData witness261) scaled261.toList = true :=
  Eq.refl true
private theorem marginRaw261 : marginCheck 14 (adjData adj261) scaled261.toList = true :=
  Eq.refl true
private theorem increasingRaw261 : increasing (vertices261.toList.map (vertexKey code261)) = true :=
  Eq.refl true
private theorem edgesRaw261 : ((orderedEdges code261) == edges261) = true :=
  Eq.refl true
private theorem adjRaw261 :
    ((predecessorsFrom code261 vertices261 edges261).toList == adj261.toList) = true :=
  Eq.refl true

private theorem adjChecked261 :
    (letI := codeOrder code261; indexedPredecessors code261.graph) = adj261 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code261 vertices261 increasingRaw261,
    beq_iff_eq.mp edgesRaw261]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw261)

private theorem strict261 :
    4 * codeD code261 < (Fintype.card code261.Vertex - 6) * codeC code261 :=
  MostafaFinal.strict_of_compact code261 adj261 witness261 scaled261 2
    adjChecked261.symm bfsRaw261 scoresRaw261 marginRaw261

private theorem decoded261 : decodeKey 4 [17, 289, 290, 561, 821] = some code261 := by
  have hserial : serialCode code261 = [17, 289, 290, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code261 (by decide) (by decide +kernel)

private def code262 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 2, 4].get⟩
private def adj262 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [9, 10, 13], [2, 7], [3, 6], [3, 9], [5, 8], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness262 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled262 : Vector Nat 14 := #v[0, 12, 23, 43, 24, 37, 3, 8, 42, 40, 10, 1, 1, 10]
private def vertices262 : Vector code262.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code262.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code262.extra 4))⟩]
private def edges262 : List (code262.Vertex × code262.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code262.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code262.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code262.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code262.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code262.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code262.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw262 : bfsCheck 14 (adjData adj262) (witnessData witness262) = true :=
  Eq.refl true
private theorem scoresRaw262 : scoresCheck 14 1 (witnessData witness262) scaled262.toList = true :=
  Eq.refl true
private theorem marginRaw262 : marginCheck 14 (adjData adj262) scaled262.toList = true :=
  Eq.refl true
private theorem increasingRaw262 : increasing (vertices262.toList.map (vertexKey code262)) = true :=
  Eq.refl true
private theorem edgesRaw262 : ((orderedEdges code262) == edges262) = true :=
  Eq.refl true
private theorem adjRaw262 :
    ((predecessorsFrom code262 vertices262 edges262).toList == adj262.toList) = true :=
  Eq.refl true

private theorem adjChecked262 :
    (letI := codeOrder code262; indexedPredecessors code262.graph) = adj262 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code262 vertices262 increasingRaw262,
    beq_iff_eq.mp edgesRaw262]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw262)

private theorem strict262 :
    4 * codeD code262 < (Fintype.card code262.Vertex - 6) * codeC code262 :=
  MostafaFinal.strict_of_compact code262 adj262 witness262 scaled262 1
    adjChecked262.symm bfsRaw262 scoresRaw262 marginRaw262

private theorem decoded262 : decodeKey 4 [17, 289, 290, 562, 820] = some code262 := by
  have hserial : serialCode code262 = [17, 289, 290, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code262 (by decide) (by decide +kernel)

private def code263 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 3, 3].get⟩
private def adj263 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [10, 11, 13], [2, 7], [3, 6], [3, 9], [8, 10], [5, 9], [5, 12], [11, 13], [5, 12]]
private def witness263 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (8, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (8, 2), (6, 2), (7, 2), (2, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled263 : Vector Nat 14 := #v[0, 24, 46, 86, 48, 61, 6, 16, 84, 80, 72, 11, 1, 11]
private def vertices263 : Vector code263.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code263.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code263.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code263.extra 4))⟩]
private def edges263 : List (code263.Vertex × code263.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code263.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code263.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code263.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code263.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code263.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code263.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code263.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw263 : bfsCheck 14 (adjData adj263) (witnessData witness263) = true :=
  Eq.refl true
private theorem scoresRaw263 : scoresCheck 14 2 (witnessData witness263) scaled263.toList = true :=
  Eq.refl true
private theorem marginRaw263 : marginCheck 14 (adjData adj263) scaled263.toList = true :=
  Eq.refl true
private theorem increasingRaw263 : increasing (vertices263.toList.map (vertexKey code263)) = true :=
  Eq.refl true
private theorem edgesRaw263 : ((orderedEdges code263) == edges263) = true :=
  Eq.refl true
private theorem adjRaw263 :
    ((predecessorsFrom code263 vertices263 edges263).toList == adj263.toList) = true :=
  Eq.refl true

private theorem adjChecked263 :
    (letI := codeOrder code263; indexedPredecessors code263.graph) = adj263 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code263 vertices263 increasingRaw263,
    beq_iff_eq.mp edgesRaw263]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw263)

private theorem strict263 :
    4 * codeD code263 < (Fintype.card code263.Vertex - 6) * codeC code263 :=
  MostafaFinal.strict_of_compact code263 adj263 witness263 scaled263 2
    adjChecked263.symm bfsRaw263 scoresRaw263 marginRaw263

private theorem decoded263 : decodeKey 4 [17, 289, 290, 563, 819] = some code263 := by
  have hserial : serialCode code263 = [17, 289, 290, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code263 (by decide) (by decide +kernel)

private def code264 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 0, 5].get⟩
private def adj264 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 9, 13], [2, 7], [6, 8], [3, 7], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness264 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled264 : Vector Nat 14 := #v[0, 48, 108, 180, 104, 168, 20, 24, 44, 56, 24, 8, 24, 56]
private def vertices264 : Vector code264.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code264.extra 4))⟩]
private def edges264 : List (code264.Vertex × code264.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code264.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code264.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code264.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code264.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code264.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code264.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw264 : bfsCheck 14 (adjData adj264) (witnessData witness264) = true :=
  Eq.refl true
private theorem scoresRaw264 : scoresCheck 14 4 (witnessData witness264) scaled264.toList = true :=
  Eq.refl true
private theorem marginRaw264 : marginCheck 14 (adjData adj264) scaled264.toList = true :=
  Eq.refl true
private theorem increasingRaw264 : increasing (vertices264.toList.map (vertexKey code264)) = true :=
  Eq.refl true
private theorem edgesRaw264 : ((orderedEdges code264) == edges264) = true :=
  Eq.refl true
private theorem adjRaw264 :
    ((predecessorsFrom code264 vertices264 edges264).toList == adj264.toList) = true :=
  Eq.refl true

private theorem adjChecked264 :
    (letI := codeOrder code264; indexedPredecessors code264.graph) = adj264 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code264 vertices264 increasingRaw264,
    beq_iff_eq.mp edgesRaw264]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw264)

private theorem strict264 :
    4 * codeD code264 < (Fintype.card code264.Vertex - 6) * codeC code264 :=
  MostafaFinal.strict_of_compact code264 adj264 witness264 scaled264 4
    adjChecked264.symm bfsRaw264 scoresRaw264 marginRaw264

private theorem decoded264 : decodeKey 4 [17, 289, 291, 560, 821] = some code264 := by
  have hserial : serialCode code264 = [17, 289, 291, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code264 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 290, 560, 822],
  [17, 289, 290, 561, 821],
  [17, 289, 290, 562, 820],
  [17, 289, 290, 563, 819],
  [17, 289, 291, 560, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code260, code261, code262, code263, code264] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded260, decoded261, decoded262, decoded263, decoded264]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict260
  · exact strict261
  · exact strict262
  · exact strict263
  · exact strict264

end ScoreK4From0260To0265
