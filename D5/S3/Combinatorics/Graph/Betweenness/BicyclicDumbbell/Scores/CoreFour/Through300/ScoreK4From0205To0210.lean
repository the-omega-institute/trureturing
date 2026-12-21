/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0205To0210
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

namespace ScoreK4From0205To0210

private def code205 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 7, 0, 3].get⟩
private def adj205 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 13], [2, 9, 11], [1, 5], [4, 6], [5, 7], [6, 8], [7, 12], [3, 10], [9, 11], [3, 10], [8, 13], [2, 12]]
private def witness205 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]
private def scaled205 : Vector Nat 14 := #v[0, 60, 90, 61, 34, 24, 14, 12, 20, 11, 1, 11, 30, 40]
private def vertices205 : Vector code205.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code205.extra 2))⟩]
private def edges205 : List (code205.Vertex × code205.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code205.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code205.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code205.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw205 : bfsCheck 14 (adjData adj205) (witnessData witness205) = true :=
  Eq.refl true
private theorem scoresRaw205 : scoresCheck 14 2 (witnessData witness205) scaled205.toList = true :=
  Eq.refl true
private theorem marginRaw205 : marginCheck 14 (adjData adj205) scaled205.toList = true :=
  Eq.refl true
private theorem increasingRaw205 : increasing (vertices205.toList.map (vertexKey code205)) = true :=
  Eq.refl true
private theorem edgesRaw205 : ((orderedEdges code205) == edges205) = true :=
  Eq.refl true
private theorem adjRaw205 :
    ((predecessorsFrom code205 vertices205 edges205).toList == adj205.toList) = true :=
  Eq.refl true

private theorem adjChecked205 :
    (letI := codeOrder code205; indexedPredecessors code205.graph) = adj205 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code205 vertices205 increasingRaw205,
    beq_iff_eq.mp edgesRaw205]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw205)

private theorem strict205 :
    4 * codeD code205 < (Fintype.card code205.Vertex - 6) * codeC code205 :=
  MostafaFinal.strict_of_compact code205 adj205 witness205 scaled205 2
    adjChecked205.symm bfsRaw205 scoresRaw205 marginRaw205

private theorem decoded205 : decodeKey 4 [16, 288, 295, 560, 819] = some code205 := by
  have hserial : serialCode code205 = [16, 288, 295, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code205 (by decide) (by decide +kernel)

private def code206 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 0, 8].get⟩
private def adj206 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 5], [1, 2], [2, 6, 13], [1, 2], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness206 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (4, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (4, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled206 : Vector Nat 14 := #v[0, 25, 73, 20, 92, 20, 42, 32, 22, 12, 12, 22, 32, 42]
private def vertices206 : Vector code206.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code206.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code206.extra 4))⟩]
private def edges206 : List (code206.Vertex × code206.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code206.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code206.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code206.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw206 : bfsCheck 14 (adjData adj206) (witnessData witness206) = true :=
  Eq.refl true
private theorem scoresRaw206 : scoresCheck 14 2 (witnessData witness206) scaled206.toList = true :=
  Eq.refl true
private theorem marginRaw206 : marginCheck 14 (adjData adj206) scaled206.toList = true :=
  Eq.refl true
private theorem increasingRaw206 : increasing (vertices206.toList.map (vertexKey code206)) = true :=
  Eq.refl true
private theorem edgesRaw206 : ((orderedEdges code206) == edges206) = true :=
  Eq.refl true
private theorem adjRaw206 :
    ((predecessorsFrom code206 vertices206 edges206).toList == adj206.toList) = true :=
  Eq.refl true

private theorem adjChecked206 :
    (letI := codeOrder code206; indexedPredecessors code206.graph) = adj206 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code206 vertices206 increasingRaw206,
    beq_iff_eq.mp edgesRaw206]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw206)

private theorem strict206 :
    4 * codeD code206 < (Fintype.card code206.Vertex - 6) * codeC code206 :=
  MostafaFinal.strict_of_compact code206 adj206 witness206 scaled206 2
    adjChecked206.symm bfsRaw206 scoresRaw206 marginRaw206

private theorem decoded206 : decodeKey 4 [16, 289, 289, 560, 824] = some code206 := by
  have hserial : serialCode code206 = [16, 289, 289, 560, 824] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code206 (by decide) (by decide +kernel)

private def code207 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 7].get⟩
private def adj207 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 13], [1, 2], [2, 4], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness207 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 4), (8, 4), (6, 2), (7, 2), (4, 2), (7, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled207 : Vector Nat 14 := #v[0, 50, 146, 40, 186, 40, 160, 78, 54, 30, 18, 30, 54, 78]
private def vertices207 : Vector code207.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code207.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code207.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code207.extra 4))⟩]
private def edges207 : List (code207.Vertex × code207.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code207.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code207.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code207.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code207.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code207.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw207 : bfsCheck 14 (adjData adj207) (witnessData witness207) = true :=
  Eq.refl true
private theorem scoresRaw207 : scoresCheck 14 4 (witnessData witness207) scaled207.toList = true :=
  Eq.refl true
private theorem marginRaw207 : marginCheck 14 (adjData adj207) scaled207.toList = true :=
  Eq.refl true
private theorem increasingRaw207 : increasing (vertices207.toList.map (vertexKey code207)) = true :=
  Eq.refl true
private theorem edgesRaw207 : ((orderedEdges code207) == edges207) = true :=
  Eq.refl true
private theorem adjRaw207 :
    ((predecessorsFrom code207 vertices207 edges207).toList == adj207.toList) = true :=
  Eq.refl true

private theorem adjChecked207 :
    (letI := codeOrder code207; indexedPredecessors code207.graph) = adj207 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code207 vertices207 increasingRaw207,
    beq_iff_eq.mp edgesRaw207]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw207)

private theorem strict207 :
    4 * codeD code207 < (Fintype.card code207.Vertex - 6) * codeC code207 :=
  MostafaFinal.strict_of_compact code207 adj207 witness207 scaled207 4
    adjChecked207.symm bfsRaw207 scoresRaw207 marginRaw207

private theorem decoded207 : decodeKey 4 [16, 289, 289, 561, 823] = some code207 := by
  have hserial : serialCode code207 = [16, 289, 289, 561, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code207 (by decide) (by decide +kernel)

private def code208 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 2, 6].get⟩
private def adj208 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [7, 8, 13], [1, 2], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness208 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (3, 1), (7, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (3, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled208 : Vector Nat 14 := #v[0, 25, 73, 20, 90, 20, 80, 84, 34, 20, 6, 6, 20, 34]
private def vertices208 : Vector code208.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code208.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code208.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code208.extra 4))⟩]
private def edges208 : List (code208.Vertex × code208.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code208.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code208.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code208.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code208.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code208.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code208.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw208 : bfsCheck 14 (adjData adj208) (witnessData witness208) = true :=
  Eq.refl true
private theorem scoresRaw208 : scoresCheck 14 2 (witnessData witness208) scaled208.toList = true :=
  Eq.refl true
private theorem marginRaw208 : marginCheck 14 (adjData adj208) scaled208.toList = true :=
  Eq.refl true
private theorem increasingRaw208 : increasing (vertices208.toList.map (vertexKey code208)) = true :=
  Eq.refl true
private theorem edgesRaw208 : ((orderedEdges code208) == edges208) = true :=
  Eq.refl true
private theorem adjRaw208 :
    ((predecessorsFrom code208 vertices208 edges208).toList == adj208.toList) = true :=
  Eq.refl true

private theorem adjChecked208 :
    (letI := codeOrder code208; indexedPredecessors code208.graph) = adj208 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code208 vertices208 increasingRaw208,
    beq_iff_eq.mp edgesRaw208]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw208)

private theorem strict208 :
    4 * codeD code208 < (Fintype.card code208.Vertex - 6) * codeC code208 :=
  MostafaFinal.strict_of_compact code208 adj208 witness208 scaled208 2
    adjChecked208.symm bfsRaw208 scoresRaw208 marginRaw208

private theorem decoded208 : decodeKey 4 [16, 289, 289, 562, 822] = some code208 := by
  have hserial : serialCode code208 = [16, 289, 289, 562, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code208 (by decide) (by decide +kernel)

private def code209 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 3, 5].get⟩
private def adj209 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [8, 9, 13], [1, 2], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness209 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 4), (9, 4), (7, 2), (8, 2), (3, 2), (8, 2), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled209 : Vector Nat 14 := #v[0, 50, 146, 40, 168, 40, 160, 168, 168, 56, 24, 8, 24, 56]
private def vertices209 : Vector code209.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code209.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code209.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code209.extra 4))⟩]
private def edges209 : List (code209.Vertex × code209.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code209.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code209.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code209.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code209.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code209.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code209.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code209.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code209.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code209.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code209.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code209.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code209.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw209 : bfsCheck 14 (adjData adj209) (witnessData witness209) = true :=
  Eq.refl true
private theorem scoresRaw209 : scoresCheck 14 4 (witnessData witness209) scaled209.toList = true :=
  Eq.refl true
private theorem marginRaw209 : marginCheck 14 (adjData adj209) scaled209.toList = true :=
  Eq.refl true
private theorem increasingRaw209 : increasing (vertices209.toList.map (vertexKey code209)) = true :=
  Eq.refl true
private theorem edgesRaw209 : ((orderedEdges code209) == edges209) = true :=
  Eq.refl true
private theorem adjRaw209 :
    ((predecessorsFrom code209 vertices209 edges209).toList == adj209.toList) = true :=
  Eq.refl true

private theorem adjChecked209 :
    (letI := codeOrder code209; indexedPredecessors code209.graph) = adj209 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code209 vertices209 increasingRaw209,
    beq_iff_eq.mp edgesRaw209]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw209)

private theorem strict209 :
    4 * codeD code209 < (Fintype.card code209.Vertex - 6) * codeC code209 :=
  MostafaFinal.strict_of_compact code209 adj209 witness209 scaled209 4
    adjChecked209.symm bfsRaw209 scoresRaw209 marginRaw209

private theorem decoded209 : decodeKey 4 [16, 289, 289, 563, 821] = some code209 := by
  have hserial : serialCode code209 = [16, 289, 289, 563, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code209 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 295, 560, 819],
  [16, 289, 289, 560, 824],
  [16, 289, 289, 561, 823],
  [16, 289, 289, 562, 822],
  [16, 289, 289, 563, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code205, code206, code207, code208, code209] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded205, decoded206, decoded207, decoded208, decoded209]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict205
  · exact strict206
  · exact strict207
  · exact strict208
  · exact strict209

end ScoreK4From0205To0210
