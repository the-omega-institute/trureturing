/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0120To0125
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

namespace ScoreK4From0120To0125

private def code120 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 6].get⟩
private def adj120 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 12], [1, 2], [2, 4], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness120 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled120 : Vector Nat 13 := #v[0, 23, 65, 18, 78, 18, 70, 30, 18, 6, 6, 18, 30]
private def vertices120 : Vector code120.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code120.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code120.extra 4))⟩]
private def edges120 : List (code120.Vertex × code120.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code120.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code120.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw120 : bfsCheck 13 (adjData adj120) (witnessData witness120) = true :=
  Eq.refl true
private theorem scoresRaw120 : scoresCheck 13 2 (witnessData witness120) scaled120.toList = true :=
  Eq.refl true
private theorem marginRaw120 : marginCheck 13 (adjData adj120) scaled120.toList = true :=
  Eq.refl true
private theorem increasingRaw120 : increasing (vertices120.toList.map (vertexKey code120)) = true :=
  Eq.refl true
private theorem edgesRaw120 : ((orderedEdges code120) == edges120) = true :=
  Eq.refl true
private theorem adjRaw120 :
    ((predecessorsFrom code120 vertices120 edges120).toList == adj120.toList) = true :=
  Eq.refl true

private theorem adjChecked120 :
    (letI := codeOrder code120; indexedPredecessors code120.graph) = adj120 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code120 vertices120 increasingRaw120,
    beq_iff_eq.mp edgesRaw120]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw120)

private theorem strict120 :
    4 * codeD code120 < (Fintype.card code120.Vertex - 6) * codeC code120 :=
  MostafaFinal.strict_of_compact code120 adj120 witness120 scaled120 2
    adjChecked120.symm bfsRaw120 scoresRaw120 marginRaw120

private theorem decoded120 : decodeKey 4 [16, 289, 289, 561, 822] = some code120 := by
  have hserial : serialCode code120 = [16, 289, 289, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code120 (by decide) (by decide +kernel)

private def code121 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 2, 5].get⟩
private def adj121 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [7, 8, 12], [1, 2], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness121 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (6, 2), (7, 2), (3, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled121 : Vector Nat 13 := #v[0, 46, 130, 36, 148, 36, 140, 144, 50, 22, 8, 22, 50]
private def vertices121 : Vector code121.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code121.extra 4))⟩]
private def edges121 : List (code121.Vertex × code121.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code121.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw121 : bfsCheck 13 (adjData adj121) (witnessData witness121) = true :=
  Eq.refl true
private theorem scoresRaw121 : scoresCheck 13 4 (witnessData witness121) scaled121.toList = true :=
  Eq.refl true
private theorem marginRaw121 : marginCheck 13 (adjData adj121) scaled121.toList = true :=
  Eq.refl true
private theorem increasingRaw121 : increasing (vertices121.toList.map (vertexKey code121)) = true :=
  Eq.refl true
private theorem edgesRaw121 : ((orderedEdges code121) == edges121) = true :=
  Eq.refl true
private theorem adjRaw121 :
    ((predecessorsFrom code121 vertices121 edges121).toList == adj121.toList) = true :=
  Eq.refl true

private theorem adjChecked121 :
    (letI := codeOrder code121; indexedPredecessors code121.graph) = adj121 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code121 vertices121 increasingRaw121,
    beq_iff_eq.mp edgesRaw121]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw121)

private theorem strict121 :
    4 * codeD code121 < (Fintype.card code121.Vertex - 6) * codeC code121 :=
  MostafaFinal.strict_of_compact code121 adj121 witness121 scaled121 4
    adjChecked121.symm bfsRaw121 scoresRaw121 marginRaw121

private theorem decoded121 : decodeKey 4 [16, 289, 289, 562, 821] = some code121 := by
  have hserial : serialCode code121 = [16, 289, 289, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code121 (by decide) (by decide +kernel)

private def code122 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 3, 4].get⟩
private def adj122 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [8, 9, 12], [1, 2], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness122 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled122 : Vector Nat 13 := #v[0, 23, 65, 18, 66, 18, 70, 72, 70, 18, 2, 2, 18]
private def vertices122 : Vector code122.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code122.extra 4))⟩]
private def edges122 : List (code122.Vertex × code122.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw122 : bfsCheck 13 (adjData adj122) (witnessData witness122) = true :=
  Eq.refl true
private theorem scoresRaw122 : scoresCheck 13 2 (witnessData witness122) scaled122.toList = true :=
  Eq.refl true
private theorem marginRaw122 : marginCheck 13 (adjData adj122) scaled122.toList = true :=
  Eq.refl true
private theorem increasingRaw122 : increasing (vertices122.toList.map (vertexKey code122)) = true :=
  Eq.refl true
private theorem edgesRaw122 : ((orderedEdges code122) == edges122) = true :=
  Eq.refl true
private theorem adjRaw122 :
    ((predecessorsFrom code122 vertices122 edges122).toList == adj122.toList) = true :=
  Eq.refl true

private theorem adjChecked122 :
    (letI := codeOrder code122; indexedPredecessors code122.graph) = adj122 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code122 vertices122 increasingRaw122,
    beq_iff_eq.mp edgesRaw122]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw122)

private theorem strict122 :
    4 * codeD code122 < (Fintype.card code122.Vertex - 6) * codeC code122 :=
  MostafaFinal.strict_of_compact code122 adj122 witness122 scaled122 2
    adjChecked122.symm bfsRaw122 scoresRaw122 marginRaw122

private theorem decoded122 : decodeKey 4 [16, 289, 289, 563, 820] = some code122 := by
  have hserial : serialCode code122 = [16, 289, 289, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code122 (by decide) (by decide +kernel)

private def code123 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 4, 3].get⟩
private def adj123 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [9, 10, 12], [1, 2], [2, 7], [6, 8], [7, 9], [4, 8], [4, 11], [10, 12], [4, 11]]
private def witness123 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (8, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (7, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (7, 2), (8, 2), (2, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled123 : Vector Nat 13 := #v[0, 46, 130, 36, 110, 36, 140, 144, 140, 128, 20, 2, 20]
private def vertices123 : Vector code123.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code123.extra 4))⟩]
private def edges123 : List (code123.Vertex × code123.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code123.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code123.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code123.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw123 : bfsCheck 13 (adjData adj123) (witnessData witness123) = true :=
  Eq.refl true
private theorem scoresRaw123 : scoresCheck 13 4 (witnessData witness123) scaled123.toList = true :=
  Eq.refl true
private theorem marginRaw123 : marginCheck 13 (adjData adj123) scaled123.toList = true :=
  Eq.refl true
private theorem increasingRaw123 : increasing (vertices123.toList.map (vertexKey code123)) = true :=
  Eq.refl true
private theorem edgesRaw123 : ((orderedEdges code123) == edges123) = true :=
  Eq.refl true
private theorem adjRaw123 :
    ((predecessorsFrom code123 vertices123 edges123).toList == adj123.toList) = true :=
  Eq.refl true

private theorem adjChecked123 :
    (letI := codeOrder code123; indexedPredecessors code123.graph) = adj123 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code123 vertices123 increasingRaw123,
    beq_iff_eq.mp edgesRaw123]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw123)

private theorem strict123 :
    4 * codeD code123 < (Fintype.card code123.Vertex - 6) * codeC code123 :=
  MostafaFinal.strict_of_compact code123 adj123 witness123 scaled123 4
    adjChecked123.symm bfsRaw123 scoresRaw123 marginRaw123

private theorem decoded123 : decodeKey 4 [16, 289, 289, 564, 819] = some code123 := by
  have hserial : serialCode code123 = [16, 289, 289, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code123 (by decide) (by decide +kernel)

private def code124 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 6].get⟩
private def adj124 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 12], [1, 6], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness124 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled124 : Vector Nat 13 := #v[0, 12, 36, 16, 39, 2, 8, 15, 9, 3, 3, 9, 15]
private def vertices124 : Vector code124.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code124.extra 4))⟩]
private def edges124 : List (code124.Vertex × code124.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code124.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw124 : bfsCheck 13 (adjData adj124) (witnessData witness124) = true :=
  Eq.refl true
private theorem scoresRaw124 : scoresCheck 13 1 (witnessData witness124) scaled124.toList = true :=
  Eq.refl true
private theorem marginRaw124 : marginCheck 13 (adjData adj124) scaled124.toList = true :=
  Eq.refl true
private theorem increasingRaw124 : increasing (vertices124.toList.map (vertexKey code124)) = true :=
  Eq.refl true
private theorem edgesRaw124 : ((orderedEdges code124) == edges124) = true :=
  Eq.refl true
private theorem adjRaw124 :
    ((predecessorsFrom code124 vertices124 edges124).toList == adj124.toList) = true :=
  Eq.refl true

private theorem adjChecked124 :
    (letI := codeOrder code124; indexedPredecessors code124.graph) = adj124 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code124 vertices124 increasingRaw124,
    beq_iff_eq.mp edgesRaw124]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw124)

private theorem strict124 :
    4 * codeD code124 < (Fintype.card code124.Vertex - 6) * codeC code124 :=
  MostafaFinal.strict_of_compact code124 adj124 witness124 scaled124 1
    adjChecked124.symm bfsRaw124 scoresRaw124 marginRaw124

private theorem decoded124 : decodeKey 4 [16, 289, 290, 560, 822] = some code124 := by
  have hserial : serialCode code124 = [16, 289, 290, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code124 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 289, 561, 822],
  [16, 289, 289, 562, 821],
  [16, 289, 289, 563, 820],
  [16, 289, 289, 564, 819],
  [16, 289, 290, 560, 822]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code120, code121, code122, code123, code124] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded120, decoded121, decoded122, decoded123, decoded124]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict120
  · exact strict121
  · exact strict122
  · exact strict123
  · exact strict124

end ScoreK4From0120To0125
