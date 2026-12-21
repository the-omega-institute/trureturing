/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0490To0495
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

namespace ScoreK4From0490To0495

private def code490 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 3, 3, 0, 3].get⟩
private def adj490 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 9], [1, 2], [6, 8, 11], [2, 7], [4, 12, 14], [5, 8], [4, 7], [2, 10], [9, 11], [4, 10], [6, 13], [12, 14], [6, 13]]
private def witness490 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 2), (4, 1), (8, 2), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 2), (3, 1), (7, 2), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (8, 2), (9, 4), (8, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 2), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (7, 4), (8, 4), (3, 2), (6, 2), (2, 2), (5, 2), (4, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled490 : Vector Nat 15 := #v[0, 52, 150, 96, 178, 80, 134, 84, 88, 80, 84, 88, 24, 2, 24]
private def vertices490 : Vector code490.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code490.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code490.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code490.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code490.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code490.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code490.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code490.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code490.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code490.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code490.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code490.extra 4))⟩]
private def edges490 : List (code490.Vertex × code490.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code490.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code490.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code490.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code490.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code490.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code490.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code490.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code490.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code490.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code490.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code490.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code490.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code490.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code490.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code490.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code490.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code490.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code490.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code490.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code490.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code490.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code490.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw490 : bfsCheck 15 (adjData adj490) (witnessData witness490) = true :=
  Eq.refl true
private theorem scoresRaw490 : scoresCheck 15 4 (witnessData witness490) scaled490.toList = true :=
  Eq.refl true
private theorem marginRaw490 : marginCheck 15 (adjData adj490) scaled490.toList = true :=
  Eq.refl true
private theorem increasingRaw490 : increasing (vertices490.toList.map (vertexKey code490)) = true :=
  Eq.refl true
private theorem edgesRaw490 : ((orderedEdges code490) == edges490) = true :=
  Eq.refl true
private theorem adjRaw490 :
    ((predecessorsFrom code490 vertices490 edges490).toList == adj490.toList) = true :=
  Eq.refl true

private theorem adjChecked490 :
    (letI := codeOrder code490; indexedPredecessors code490.graph) = adj490 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code490 vertices490 increasingRaw490,
    beq_iff_eq.mp edgesRaw490]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw490)

private theorem strict490 :
    4 * codeD code490 < (Fintype.card code490.Vertex - 6) * codeC code490 :=
  MostafaFinal.strict_of_compact code490 adj490 witness490 scaled490 4
    adjChecked490.symm bfsRaw490 scoresRaw490 marginRaw490

private theorem decoded490 : decodeKey 4 [18, 291, 291, 560, 819] = some code490 := by
  have hserial : serialCode code490 = [18, 291, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code490 (by decide) (by decide +kernel)

private def code491 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 0, 6].get⟩
private def adj491 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 9, 14], [2, 3], [2, 8], [4, 7], [5, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness491 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 2), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (3, 2), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (3, 1), (6, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (3, 1), (6, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled491 : Vector Nat 15 := #v[0, 26, 88, 48, 103, 102, 66, 5, 8, 38, 22, 6, 6, 22, 38]
private def vertices491 : Vector code491.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code491.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code491.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code491.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code491.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code491.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code491.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code491.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code491.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code491.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code491.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code491.extra 4))⟩]
private def edges491 : List (code491.Vertex × code491.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code491.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code491.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code491.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code491.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code491.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code491.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code491.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code491.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code491.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code491.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code491.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code491.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code491.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code491.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code491.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code491.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code491.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code491.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code491.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code491.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code491.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code491.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw491 : bfsCheck 15 (adjData adj491) (witnessData witness491) = true :=
  Eq.refl true
private theorem scoresRaw491 : scoresCheck 15 2 (witnessData witness491) scaled491.toList = true :=
  Eq.refl true
private theorem marginRaw491 : marginCheck 15 (adjData adj491) scaled491.toList = true :=
  Eq.refl true
private theorem increasingRaw491 : increasing (vertices491.toList.map (vertexKey code491)) = true :=
  Eq.refl true
private theorem edgesRaw491 : ((orderedEdges code491) == edges491) = true :=
  Eq.refl true
private theorem adjRaw491 :
    ((predecessorsFrom code491 vertices491 edges491).toList == adj491.toList) = true :=
  Eq.refl true

private theorem adjChecked491 :
    (letI := codeOrder code491; indexedPredecessors code491.graph) = adj491 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code491 vertices491 increasingRaw491,
    beq_iff_eq.mp edgesRaw491]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw491)

private theorem strict491 :
    4 * codeD code491 < (Fintype.card code491.Vertex - 6) * codeC code491 :=
  MostafaFinal.strict_of_compact code491 adj491 witness491 scaled491 2
    adjChecked491.symm bfsRaw491 scoresRaw491 marginRaw491

private theorem decoded491 : decodeKey 4 [19, 288, 290, 560, 822] = some code491 := by
  have hserial : serialCode code491 = [19, 288, 290, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code491 (by decide) (by decide +kernel)

private def code492 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 1, 5].get⟩
private def adj492 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [9, 10, 14], [2, 3], [2, 8], [4, 7], [4, 5], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness492 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 2), (6, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (4, 2), (2, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 1), (3, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (2, 1), (6, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (5, 2), (3, 2), (7, 2), (7, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (2, 1), (6, 1), (6, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled492 : Vector Nat 15 := #v[0, 52, 176, 96, 206, 188, 132, 10, 16, 192, 62, 26, 8, 26, 62]
private def vertices492 : Vector code492.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code492.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code492.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code492.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code492.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code492.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code492.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code492.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code492.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code492.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code492.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code492.extra 4))⟩]
private def edges492 : List (code492.Vertex × code492.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code492.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code492.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code492.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code492.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code492.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code492.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code492.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code492.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code492.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code492.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code492.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code492.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code492.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code492.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code492.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code492.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code492.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code492.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code492.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code492.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code492.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code492.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw492 : bfsCheck 15 (adjData adj492) (witnessData witness492) = true :=
  Eq.refl true
private theorem scoresRaw492 : scoresCheck 15 4 (witnessData witness492) scaled492.toList = true :=
  Eq.refl true
private theorem marginRaw492 : marginCheck 15 (adjData adj492) scaled492.toList = true :=
  Eq.refl true
private theorem increasingRaw492 : increasing (vertices492.toList.map (vertexKey code492)) = true :=
  Eq.refl true
private theorem edgesRaw492 : ((orderedEdges code492) == edges492) = true :=
  Eq.refl true
private theorem adjRaw492 :
    ((predecessorsFrom code492 vertices492 edges492).toList == adj492.toList) = true :=
  Eq.refl true

private theorem adjChecked492 :
    (letI := codeOrder code492; indexedPredecessors code492.graph) = adj492 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code492 vertices492 increasingRaw492,
    beq_iff_eq.mp edgesRaw492]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw492)

private theorem strict492 :
    4 * codeD code492 < (Fintype.card code492.Vertex - 6) * codeC code492 :=
  MostafaFinal.strict_of_compact code492 adj492 witness492 scaled492 4
    adjChecked492.symm bfsRaw492 scoresRaw492 marginRaw492

private theorem decoded492 : decodeKey 4 [19, 288, 290, 561, 821] = some code492 := by
  have hserial : serialCode code492 = [19, 288, 290, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code492 (by decide) (by decide +kernel)

private def code493 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 2, 4].get⟩
private def adj493 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [10, 11, 14], [2, 3], [2, 8], [4, 7], [4, 10], [5, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness493 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (8, 1), (3, 1), (5, 1), (6, 2), (6, 1), (7, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (7, 1), (2, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (6, 1), (1, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (0, 1), (5, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (5, 1), (0, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (5, 2), (2, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (4, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (1, 1), (6, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (6, 1), (8, 1), (5, 1), (2, 1), (7, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (6, 1), (8, 1), (5, 1), (2, 1), (7, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (1, 1), (6, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled493 : Vector Nat 15 := #v[0, 26, 88, 48, 103, 82, 66, 5, 8, 96, 90, 22, 2, 2, 22]
private def vertices493 : Vector code493.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code493.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code493.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code493.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code493.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code493.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code493.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code493.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code493.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code493.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code493.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code493.extra 4))⟩]
private def edges493 : List (code493.Vertex × code493.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code493.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code493.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code493.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code493.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code493.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code493.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code493.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code493.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code493.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code493.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code493.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code493.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code493.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code493.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code493.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code493.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code493.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code493.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code493.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code493.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code493.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code493.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw493 : bfsCheck 15 (adjData adj493) (witnessData witness493) = true :=
  Eq.refl true
private theorem scoresRaw493 : scoresCheck 15 2 (witnessData witness493) scaled493.toList = true :=
  Eq.refl true
private theorem marginRaw493 : marginCheck 15 (adjData adj493) scaled493.toList = true :=
  Eq.refl true
private theorem increasingRaw493 : increasing (vertices493.toList.map (vertexKey code493)) = true :=
  Eq.refl true
private theorem edgesRaw493 : ((orderedEdges code493) == edges493) = true :=
  Eq.refl true
private theorem adjRaw493 :
    ((predecessorsFrom code493 vertices493 edges493).toList == adj493.toList) = true :=
  Eq.refl true

private theorem adjChecked493 :
    (letI := codeOrder code493; indexedPredecessors code493.graph) = adj493 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code493 vertices493 increasingRaw493,
    beq_iff_eq.mp edgesRaw493]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw493)

private theorem strict493 :
    4 * codeD code493 < (Fintype.card code493.Vertex - 6) * codeC code493 :=
  MostafaFinal.strict_of_compact code493 adj493 witness493 scaled493 2
    adjChecked493.symm bfsRaw493 scoresRaw493 marginRaw493

private theorem decoded493 : decodeKey 4 [19, 288, 290, 562, 820] = some code493 := by
  have hserial : serialCode code493 = [19, 288, 290, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code493 (by decide) (by decide +kernel)

private def code494 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 3, 3].get⟩
private def adj494 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [11, 12, 14], [2, 3], [2, 8], [4, 7], [4, 10], [9, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness494 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (9, 1), (3, 1), (5, 1), (6, 2), (6, 1), (7, 1), (8, 1), (10, 1), (11, 2), (10, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (8, 1), (2, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (7, 1), (1, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (0, 1), (6, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (6, 1), (0, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (6, 2), (2, 1), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (5, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 1), (9, 1), (6, 1), (8, 1), (5, 1), (1, 1), (7, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 2), (10, 2), (7, 2), (9, 2), (6, 2), (2, 2), (8, 2), (8, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (6, 1), (8, 1), (5, 1), (1, 1), (7, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled494 : Vector Nat 15 := #v[0, 52, 176, 96, 206, 134, 132, 10, 16, 192, 180, 160, 24, 2, 24]
private def vertices494 : Vector code494.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code494.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code494.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code494.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code494.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code494.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code494.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code494.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code494.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code494.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code494.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code494.extra 4))⟩]
private def edges494 : List (code494.Vertex × code494.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code494.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code494.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code494.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code494.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code494.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code494.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code494.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code494.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code494.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code494.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code494.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code494.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code494.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code494.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code494.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code494.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code494.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code494.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code494.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code494.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code494.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code494.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw494 : bfsCheck 15 (adjData adj494) (witnessData witness494) = true :=
  Eq.refl true
private theorem scoresRaw494 : scoresCheck 15 4 (witnessData witness494) scaled494.toList = true :=
  Eq.refl true
private theorem marginRaw494 : marginCheck 15 (adjData adj494) scaled494.toList = true :=
  Eq.refl true
private theorem increasingRaw494 : increasing (vertices494.toList.map (vertexKey code494)) = true :=
  Eq.refl true
private theorem edgesRaw494 : ((orderedEdges code494) == edges494) = true :=
  Eq.refl true
private theorem adjRaw494 :
    ((predecessorsFrom code494 vertices494 edges494).toList == adj494.toList) = true :=
  Eq.refl true

private theorem adjChecked494 :
    (letI := codeOrder code494; indexedPredecessors code494.graph) = adj494 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code494 vertices494 increasingRaw494,
    beq_iff_eq.mp edgesRaw494]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw494)

private theorem strict494 :
    4 * codeD code494 < (Fintype.card code494.Vertex - 6) * codeC code494 :=
  MostafaFinal.strict_of_compact code494 adj494 witness494 scaled494 4
    adjChecked494.symm bfsRaw494 scoresRaw494 marginRaw494

private theorem decoded494 : decodeKey 4 [19, 288, 290, 563, 819] = some code494 := by
  have hserial : serialCode code494 = [19, 288, 290, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code494 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 291, 291, 560, 819],
  [19, 288, 290, 560, 822],
  [19, 288, 290, 561, 821],
  [19, 288, 290, 562, 820],
  [19, 288, 290, 563, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code490, code491, code492, code493, code494] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded490, decoded491, decoded492, decoded493, decoded494]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict490
  · exact strict491
  · exact strict492
  · exact strict493
  · exact strict494

end ScoreK4From0490To0495
