/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0420To0425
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

namespace ScoreK4From0420To0425

private def code420 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 0, 8].get⟩
private def adj420 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 6], [2, 3], [3, 7, 14], [2, 3], [5, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness420 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (4, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (4, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled420 : Vector Nat 15 := #v[0, 26, 49, 91, 30, 108, 30, 48, 36, 24, 12, 12, 24, 36, 48]
private def vertices420 : Vector code420.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code420.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code420.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code420.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code420.extra 4))⟩]
private def edges420 : List (code420.Vertex × code420.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code420.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code420.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code420.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code420.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code420.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code420.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code420.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code420.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code420.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code420.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code420.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code420.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code420.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code420.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code420.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw420 : bfsCheck 15 (adjData adj420) (witnessData witness420) = true :=
  Eq.refl true
private theorem scoresRaw420 : scoresCheck 15 2 (witnessData witness420) scaled420.toList = true :=
  Eq.refl true
private theorem marginRaw420 : marginCheck 15 (adjData adj420) scaled420.toList = true :=
  Eq.refl true
private theorem increasingRaw420 : increasing (vertices420.toList.map (vertexKey code420)) = true :=
  Eq.refl true
private theorem edgesRaw420 : ((orderedEdges code420) == edges420) = true :=
  Eq.refl true
private theorem adjRaw420 :
    ((predecessorsFrom code420 vertices420 edges420).toList == adj420.toList) = true :=
  Eq.refl true

private theorem adjChecked420 :
    (letI := codeOrder code420; indexedPredecessors code420.graph) = adj420 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code420 vertices420 increasingRaw420,
    beq_iff_eq.mp edgesRaw420]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw420)

private theorem strict420 :
    4 * codeD code420 < (Fintype.card code420.Vertex - 6) * codeC code420 :=
  MostafaFinal.strict_of_compact code420 adj420 witness420 scaled420 2
    adjChecked420.symm bfsRaw420 scoresRaw420 marginRaw420

private theorem decoded420 : decodeKey 4 [17, 289, 289, 560, 824] = some code420 := by
  have hserial : serialCode code420 = [17, 289, 289, 560, 824] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code420 (by decide) (by decide +kernel)

private def code421 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 1, 7].get⟩
private def adj421 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [7, 8, 14], [2, 3], [3, 5], [5, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness421 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(10, 4), (9, 4), (8, 4), (6, 2), (7, 2), (4, 2), (7, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled421 : Vector Nat 15 := #v[0, 52, 98, 182, 60, 214, 60, 192, 88, 60, 32, 18, 32, 60, 88]
private def vertices421 : Vector code421.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code421.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code421.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code421.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code421.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code421.extra 4))⟩]
private def edges421 : List (code421.Vertex × code421.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code421.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code421.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code421.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code421.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code421.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code421.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code421.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code421.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code421.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code421.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code421.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code421.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code421.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code421.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code421.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code421.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw421 : bfsCheck 15 (adjData adj421) (witnessData witness421) = true :=
  Eq.refl true
private theorem scoresRaw421 : scoresCheck 15 4 (witnessData witness421) scaled421.toList = true :=
  Eq.refl true
private theorem marginRaw421 : marginCheck 15 (adjData adj421) scaled421.toList = true :=
  Eq.refl true
private theorem increasingRaw421 : increasing (vertices421.toList.map (vertexKey code421)) = true :=
  Eq.refl true
private theorem edgesRaw421 : ((orderedEdges code421) == edges421) = true :=
  Eq.refl true
private theorem adjRaw421 :
    ((predecessorsFrom code421 vertices421 edges421).toList == adj421.toList) = true :=
  Eq.refl true

private theorem adjChecked421 :
    (letI := codeOrder code421; indexedPredecessors code421.graph) = adj421 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code421 vertices421 increasingRaw421,
    beq_iff_eq.mp edgesRaw421]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw421)

private theorem strict421 :
    4 * codeD code421 < (Fintype.card code421.Vertex - 6) * codeC code421 :=
  MostafaFinal.strict_of_compact code421 adj421 witness421 scaled421 4
    adjChecked421.symm bfsRaw421 scoresRaw421 marginRaw421

private theorem decoded421 : decodeKey 4 [17, 289, 289, 561, 823] = some code421 := by
  have hserial : serialCode code421 = [17, 289, 289, 561, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code421 (by decide) (by decide +kernel)

private def code422 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 2, 6].get⟩
private def adj422 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [8, 9, 14], [2, 3], [3, 8], [5, 7], [5, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness422 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (10, 2), (10, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (3, 1), (7, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (3, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled422 : Vector Nat 15 := #v[0, 26, 49, 91, 30, 102, 30, 96, 98, 38, 22, 6, 6, 22, 38]
private def vertices422 : Vector code422.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code422.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code422.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code422.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code422.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code422.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code422.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code422.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code422.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code422.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code422.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code422.extra 4))⟩]
private def edges422 : List (code422.Vertex × code422.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code422.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code422.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code422.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code422.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code422.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code422.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code422.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code422.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code422.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code422.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code422.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code422.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code422.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code422.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code422.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code422.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code422.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code422.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code422.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code422.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code422.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code422.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw422 : bfsCheck 15 (adjData adj422) (witnessData witness422) = true :=
  Eq.refl true
private theorem scoresRaw422 : scoresCheck 15 2 (witnessData witness422) scaled422.toList = true :=
  Eq.refl true
private theorem marginRaw422 : marginCheck 15 (adjData adj422) scaled422.toList = true :=
  Eq.refl true
private theorem increasingRaw422 : increasing (vertices422.toList.map (vertexKey code422)) = true :=
  Eq.refl true
private theorem edgesRaw422 : ((orderedEdges code422) == edges422) = true :=
  Eq.refl true
private theorem adjRaw422 :
    ((predecessorsFrom code422 vertices422 edges422).toList == adj422.toList) = true :=
  Eq.refl true

private theorem adjChecked422 :
    (letI := codeOrder code422; indexedPredecessors code422.graph) = adj422 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code422 vertices422 increasingRaw422,
    beq_iff_eq.mp edgesRaw422]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw422)

private theorem strict422 :
    4 * codeD code422 < (Fintype.card code422.Vertex - 6) * codeC code422 :=
  MostafaFinal.strict_of_compact code422 adj422 witness422 scaled422 2
    adjChecked422.symm bfsRaw422 scoresRaw422 marginRaw422

private theorem decoded422 : decodeKey 4 [17, 289, 289, 562, 822] = some code422 := by
  have hserial : serialCode code422 = [17, 289, 289, 562, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code422 (by decide) (by decide +kernel)

private def code423 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 3, 5].get⟩
private def adj423 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [9, 10, 14], [2, 3], [3, 8], [7, 9], [5, 8], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness423 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (8, 2), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (11, 4), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(11, 4), (10, 4), (9, 4), (7, 2), (8, 2), (3, 2), (8, 2), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled423 : Vector Nat 15 := #v[0, 52, 98, 182, 60, 188, 60, 192, 196, 192, 62, 26, 8, 26, 62]
private def vertices423 : Vector code423.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code423.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code423.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code423.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code423.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code423.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code423.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code423.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code423.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code423.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code423.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code423.extra 4))⟩]
private def edges423 : List (code423.Vertex × code423.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code423.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code423.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code423.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code423.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code423.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code423.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code423.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code423.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code423.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code423.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code423.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code423.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code423.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code423.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code423.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code423.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code423.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code423.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code423.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code423.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code423.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code423.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw423 : bfsCheck 15 (adjData adj423) (witnessData witness423) = true :=
  Eq.refl true
private theorem scoresRaw423 : scoresCheck 15 4 (witnessData witness423) scaled423.toList = true :=
  Eq.refl true
private theorem marginRaw423 : marginCheck 15 (adjData adj423) scaled423.toList = true :=
  Eq.refl true
private theorem increasingRaw423 : increasing (vertices423.toList.map (vertexKey code423)) = true :=
  Eq.refl true
private theorem edgesRaw423 : ((orderedEdges code423) == edges423) = true :=
  Eq.refl true
private theorem adjRaw423 :
    ((predecessorsFrom code423 vertices423 edges423).toList == adj423.toList) = true :=
  Eq.refl true

private theorem adjChecked423 :
    (letI := codeOrder code423; indexedPredecessors code423.graph) = adj423 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code423 vertices423 increasingRaw423,
    beq_iff_eq.mp edgesRaw423]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw423)

private theorem strict423 :
    4 * codeD code423 < (Fintype.card code423.Vertex - 6) * codeC code423 :=
  MostafaFinal.strict_of_compact code423 adj423 witness423 scaled423 4
    adjChecked423.symm bfsRaw423 scoresRaw423 marginRaw423

private theorem decoded423 : decodeKey 4 [17, 289, 289, 563, 821] = some code423 := by
  have hserial : serialCode code423 = [17, 289, 289, 563, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code423 (by decide) (by decide +kernel)

private def code424 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 4, 4].get⟩
private def adj424 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [10, 11, 14], [2, 3], [3, 8], [7, 9], [8, 10], [5, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness424 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (9, 2), (3, 1), (5, 2), (6, 2), (7, 2), (8, 2), (10, 2), (11, 2), (11, 2), (10, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (8, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (7, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(11, 2), (10, 2), (9, 2), (7, 1), (8, 1), (2, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(11, 2), (10, 2), (9, 2), (7, 1), (8, 1), (2, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled424 : Vector Nat 15 := #v[0, 26, 49, 91, 30, 82, 30, 96, 98, 96, 90, 22, 2, 2, 22]
private def vertices424 : Vector code424.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code424.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code424.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code424.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code424.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code424.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code424.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code424.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code424.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code424.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code424.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code424.extra 4))⟩]
private def edges424 : List (code424.Vertex × code424.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code424.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code424.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code424.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code424.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code424.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code424.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code424.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code424.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code424.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code424.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code424.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code424.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code424.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code424.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code424.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code424.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code424.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code424.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code424.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code424.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code424.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code424.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw424 : bfsCheck 15 (adjData adj424) (witnessData witness424) = true :=
  Eq.refl true
private theorem scoresRaw424 : scoresCheck 15 2 (witnessData witness424) scaled424.toList = true :=
  Eq.refl true
private theorem marginRaw424 : marginCheck 15 (adjData adj424) scaled424.toList = true :=
  Eq.refl true
private theorem increasingRaw424 : increasing (vertices424.toList.map (vertexKey code424)) = true :=
  Eq.refl true
private theorem edgesRaw424 : ((orderedEdges code424) == edges424) = true :=
  Eq.refl true
private theorem adjRaw424 :
    ((predecessorsFrom code424 vertices424 edges424).toList == adj424.toList) = true :=
  Eq.refl true

private theorem adjChecked424 :
    (letI := codeOrder code424; indexedPredecessors code424.graph) = adj424 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code424 vertices424 increasingRaw424,
    beq_iff_eq.mp edgesRaw424]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw424)

private theorem strict424 :
    4 * codeD code424 < (Fintype.card code424.Vertex - 6) * codeC code424 :=
  MostafaFinal.strict_of_compact code424 adj424 witness424 scaled424 2
    adjChecked424.symm bfsRaw424 scoresRaw424 marginRaw424

private theorem decoded424 : decodeKey 4 [17, 289, 289, 564, 820] = some code424 := by
  have hserial : serialCode code424 = [17, 289, 289, 564, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code424 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 289, 560, 824],
  [17, 289, 289, 561, 823],
  [17, 289, 289, 562, 822],
  [17, 289, 289, 563, 821],
  [17, 289, 289, 564, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code420, code421, code422, code423, code424] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded420, decoded421, decoded422, decoded423, decoded424]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict420
  · exact strict421
  · exact strict422
  · exact strict423
  · exact strict424

end ScoreK4From0420To0425
