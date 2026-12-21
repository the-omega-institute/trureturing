/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0230To0235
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

namespace ScoreK4From0230To0235

private def code230 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 3, 3].get⟩
private def adj230 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [10, 11, 13], [2, 3], [1, 7], [2, 6], [2, 9], [8, 10], [4, 9], [4, 12], [11, 13], [4, 12]]
private def witness230 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (8, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (7, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (4, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (6, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (0, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (1, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (6, 2), (8, 2), (2, 2), (7, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (1, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled230 : Vector Nat 14 := #v[0, 56, 176, 42, 122, 66, 42, 66, 168, 160, 144, 22, 2, 22]
private def vertices230 : Vector code230.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code230.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code230.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code230.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code230.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code230.extra 4))⟩]
private def edges230 : List (code230.Vertex × code230.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code230.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code230.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code230.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code230.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code230.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code230.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code230.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code230.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code230.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code230.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw230 : bfsCheck 14 (adjData adj230) (witnessData witness230) = true :=
  Eq.refl true
private theorem scoresRaw230 : scoresCheck 14 4 (witnessData witness230) scaled230.toList = true :=
  Eq.refl true
private theorem marginRaw230 : marginCheck 14 (adjData adj230) scaled230.toList = true :=
  Eq.refl true
private theorem increasingRaw230 : increasing (vertices230.toList.map (vertexKey code230)) = true :=
  Eq.refl true
private theorem edgesRaw230 : ((orderedEdges code230) == edges230) = true :=
  Eq.refl true
private theorem adjRaw230 :
    ((predecessorsFrom code230 vertices230 edges230).toList == adj230.toList) = true :=
  Eq.refl true

private theorem adjChecked230 :
    (letI := codeOrder code230; indexedPredecessors code230.graph) = adj230 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code230 vertices230 increasingRaw230,
    beq_iff_eq.mp edgesRaw230]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw230)

private theorem strict230 :
    4 * codeD code230 < (Fintype.card code230.Vertex - 6) * codeC code230 :=
  MostafaFinal.strict_of_compact code230 adj230 witness230 scaled230 4
    adjChecked230.symm bfsRaw230 scoresRaw230 marginRaw230

private theorem decoded230 : decodeKey 4 [16, 290, 290, 563, 819] = some code230 := by
  have hserial : serialCode code230 = [16, 290, 290, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code230 (by decide) (by decide +kernel)

private def code231 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 0, 5].get⟩
private def adj231 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 9, 13], [2, 3], [1, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness231 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (5, 2), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled231 : Vector Nat 14 := #v[0, 30, 90, 34, 84, 44, 10, 20, 30, 28, 12, 4, 12, 28]
private def vertices231 : Vector code231.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code231.extra 4))⟩]
private def edges231 : List (code231.Vertex × code231.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code231.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code231.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code231.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code231.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code231.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code231.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code231.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code231.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw231 : bfsCheck 14 (adjData adj231) (witnessData witness231) = true :=
  Eq.refl true
private theorem scoresRaw231 : scoresCheck 14 2 (witnessData witness231) scaled231.toList = true :=
  Eq.refl true
private theorem marginRaw231 : marginCheck 14 (adjData adj231) scaled231.toList = true :=
  Eq.refl true
private theorem increasingRaw231 : increasing (vertices231.toList.map (vertexKey code231)) = true :=
  Eq.refl true
private theorem edgesRaw231 : ((orderedEdges code231) == edges231) = true :=
  Eq.refl true
private theorem adjRaw231 :
    ((predecessorsFrom code231 vertices231 edges231).toList == adj231.toList) = true :=
  Eq.refl true

private theorem adjChecked231 :
    (letI := codeOrder code231; indexedPredecessors code231.graph) = adj231 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code231 vertices231 increasingRaw231,
    beq_iff_eq.mp edgesRaw231]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw231)

private theorem strict231 :
    4 * codeD code231 < (Fintype.card code231.Vertex - 6) * codeC code231 :=
  MostafaFinal.strict_of_compact code231 adj231 witness231 scaled231 2
    adjChecked231.symm bfsRaw231 scoresRaw231 marginRaw231

private theorem decoded231 : decodeKey 4 [16, 290, 291, 560, 821] = some code231 := by
  have hserial : serialCode code231 = [16, 290, 291, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code231 (by decide) (by decide +kernel)

private def code232 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 1, 4].get⟩
private def adj232 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [9, 10, 13], [2, 3], [1, 7], [6, 8], [2, 7], [2, 4], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness232 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled232 : Vector Nat 14 := #v[0, 15, 45, 17, 37, 22, 5, 10, 15, 40, 10, 1, 1, 10]
private def vertices232 : Vector code232.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code232.extra 4))⟩]
private def edges232 : List (code232.Vertex × code232.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code232.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code232.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code232.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code232.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code232.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code232.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw232 : bfsCheck 14 (adjData adj232) (witnessData witness232) = true :=
  Eq.refl true
private theorem scoresRaw232 : scoresCheck 14 1 (witnessData witness232) scaled232.toList = true :=
  Eq.refl true
private theorem marginRaw232 : marginCheck 14 (adjData adj232) scaled232.toList = true :=
  Eq.refl true
private theorem increasingRaw232 : increasing (vertices232.toList.map (vertexKey code232)) = true :=
  Eq.refl true
private theorem edgesRaw232 : ((orderedEdges code232) == edges232) = true :=
  Eq.refl true
private theorem adjRaw232 :
    ((predecessorsFrom code232 vertices232 edges232).toList == adj232.toList) = true :=
  Eq.refl true

private theorem adjChecked232 :
    (letI := codeOrder code232; indexedPredecessors code232.graph) = adj232 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code232 vertices232 increasingRaw232,
    beq_iff_eq.mp edgesRaw232]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw232)

private theorem strict232 :
    4 * codeD code232 < (Fintype.card code232.Vertex - 6) * codeC code232 :=
  MostafaFinal.strict_of_compact code232 adj232 witness232 scaled232 1
    adjChecked232.symm bfsRaw232 scoresRaw232 marginRaw232

private theorem decoded232 : decodeKey 4 [16, 290, 291, 561, 820] = some code232 := by
  have hserial : serialCode code232 = [16, 290, 291, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code232 (by decide) (by decide +kernel)

private def code233 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 2, 3].get⟩
private def adj233 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [10, 11, 13], [2, 3], [1, 7], [6, 8], [2, 7], [2, 10], [4, 9], [4, 12], [11, 13], [4, 12]]
private def witness233 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (6, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 2), (6, 2), (8, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled233 : Vector Nat 14 := #v[0, 30, 90, 34, 61, 44, 10, 20, 30, 80, 72, 11, 1, 11]
private def vertices233 : Vector code233.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code233.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code233.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code233.extra 4))⟩]
private def edges233 : List (code233.Vertex × code233.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code233.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code233.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code233.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code233.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code233.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code233.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code233.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw233 : bfsCheck 14 (adjData adj233) (witnessData witness233) = true :=
  Eq.refl true
private theorem scoresRaw233 : scoresCheck 14 2 (witnessData witness233) scaled233.toList = true :=
  Eq.refl true
private theorem marginRaw233 : marginCheck 14 (adjData adj233) scaled233.toList = true :=
  Eq.refl true
private theorem increasingRaw233 : increasing (vertices233.toList.map (vertexKey code233)) = true :=
  Eq.refl true
private theorem edgesRaw233 : ((orderedEdges code233) == edges233) = true :=
  Eq.refl true
private theorem adjRaw233 :
    ((predecessorsFrom code233 vertices233 edges233).toList == adj233.toList) = true :=
  Eq.refl true

private theorem adjChecked233 :
    (letI := codeOrder code233; indexedPredecessors code233.graph) = adj233 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code233 vertices233 increasingRaw233,
    beq_iff_eq.mp edgesRaw233]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw233)

private theorem strict233 :
    4 * codeD code233 < (Fintype.card code233.Vertex - 6) * codeC code233 :=
  MostafaFinal.strict_of_compact code233 adj233 witness233 scaled233 2
    adjChecked233.symm bfsRaw233 scoresRaw233 marginRaw233

private theorem decoded233 : decodeKey 4 [16, 290, 291, 562, 819] = some code233 := by
  have hserial : serialCode code233 = [16, 290, 291, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code233 (by decide) (by decide +kernel)

private def code234 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 4, 0, 4].get⟩
private def adj234 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 10, 13], [2, 3], [1, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness234 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled234 : Vector Nat 14 := #v[0, 38, 90, 39, 74, 47, 14, 17, 25, 34, 20, 2, 2, 20]
private def vertices234 : Vector code234.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code234.extra 4))⟩]
private def edges234 : List (code234.Vertex × code234.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code234.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code234.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code234.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code234.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw234 : bfsCheck 14 (adjData adj234) (witnessData witness234) = true :=
  Eq.refl true
private theorem scoresRaw234 : scoresCheck 14 2 (witnessData witness234) scaled234.toList = true :=
  Eq.refl true
private theorem marginRaw234 : marginCheck 14 (adjData adj234) scaled234.toList = true :=
  Eq.refl true
private theorem increasingRaw234 : increasing (vertices234.toList.map (vertexKey code234)) = true :=
  Eq.refl true
private theorem edgesRaw234 : ((orderedEdges code234) == edges234) = true :=
  Eq.refl true
private theorem adjRaw234 :
    ((predecessorsFrom code234 vertices234 edges234).toList == adj234.toList) = true :=
  Eq.refl true

private theorem adjChecked234 :
    (letI := codeOrder code234; indexedPredecessors code234.graph) = adj234 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code234 vertices234 increasingRaw234,
    beq_iff_eq.mp edgesRaw234]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw234)

private theorem strict234 :
    4 * codeD code234 < (Fintype.card code234.Vertex - 6) * codeC code234 :=
  MostafaFinal.strict_of_compact code234 adj234 witness234 scaled234 2
    adjChecked234.symm bfsRaw234 scoresRaw234 marginRaw234

private theorem decoded234 : decodeKey 4 [16, 290, 292, 560, 820] = some code234 := by
  have hserial : serialCode code234 = [16, 290, 292, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code234 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 290, 290, 563, 819],
  [16, 290, 291, 560, 821],
  [16, 290, 291, 561, 820],
  [16, 290, 291, 562, 819],
  [16, 290, 292, 560, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code230, code231, code232, code233, code234] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded230, decoded231, decoded232, decoded233, decoded234]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict230
  · exact strict231
  · exact strict232
  · exact strict233
  · exact strict234

end ScoreK4From0230To0235
