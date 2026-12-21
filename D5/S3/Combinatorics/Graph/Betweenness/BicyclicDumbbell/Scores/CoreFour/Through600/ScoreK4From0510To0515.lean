/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0510To0515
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

namespace ScoreK4From0510To0515

private def code510 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 4, 0, 3].get⟩
private def adj510 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 11], [2, 4], [4, 12, 14], [2, 3], [2, 9], [8, 10], [9, 11], [4, 10], [6, 13], [12, 14], [6, 13]]
private def witness510 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 2), (4, 2), (2, 2), (6, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled510 : Vector Nat 15 := #v[0, 26, 94, 48, 94, 70, 67, 66, 22, 14, 14, 22, 12, 1, 12]
private def vertices510 : Vector code510.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code510.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code510.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code510.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code510.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code510.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code510.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code510.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code510.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code510.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code510.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code510.extra 4))⟩]
private def edges510 : List (code510.Vertex × code510.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code510.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code510.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code510.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code510.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code510.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code510.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code510.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code510.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code510.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code510.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code510.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code510.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code510.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code510.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code510.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code510.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code510.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code510.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code510.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code510.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code510.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code510.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw510 : bfsCheck 15 (adjData adj510) (witnessData witness510) = true :=
  Eq.refl true
private theorem scoresRaw510 : scoresCheck 15 2 (witnessData witness510) scaled510.toList = true :=
  Eq.refl true
private theorem marginRaw510 : marginCheck 15 (adjData adj510) scaled510.toList = true :=
  Eq.refl true
private theorem increasingRaw510 : increasing (vertices510.toList.map (vertexKey code510)) = true :=
  Eq.refl true
private theorem edgesRaw510 : ((orderedEdges code510) == edges510) = true :=
  Eq.refl true
private theorem adjRaw510 :
    ((predecessorsFrom code510 vertices510 edges510).toList == adj510.toList) = true :=
  Eq.refl true

private theorem adjChecked510 :
    (letI := codeOrder code510; indexedPredecessors code510.graph) = adj510 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code510 vertices510 increasingRaw510,
    beq_iff_eq.mp edgesRaw510]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw510)

private theorem strict510 :
    4 * codeD code510 < (Fintype.card code510.Vertex - 6) * codeC code510 :=
  MostafaFinal.strict_of_compact code510 adj510 witness510 scaled510 2
    adjChecked510.symm bfsRaw510 scoresRaw510 marginRaw510

private theorem decoded510 : decodeKey 4 [19, 289, 292, 560, 819] = some code510 := by
  have hserial : serialCode code510 = [19, 289, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code510 (by decide) (by decide +kernel)

private def code511 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 2, 2, 0, 4].get⟩
private def adj511 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [6, 7, 10], [2, 7], [4, 11, 14], [4, 5], [2, 3], [2, 10], [4, 9], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness511 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 2), (5, 1), (8, 2), (6, 1), (3, 1), (5, 1), (6, 1), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 2), (4, 1), (7, 2), (5, 1), (2, 1), (4, 1), (5, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 2), (3, 1), (6, 2), (4, 1), (1, 1), (3, 1), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (3, 1), (5, 1), (2, 1), (4, 1), (7, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (3, 1), (5, 1), (2, 1), (4, 1), (7, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled511 : Vector Nat 15 := #v[0, 26, 84, 48, 94, 41, 82, 43, 66, 41, 43, 22, 2, 2, 22]
private def vertices511 : Vector code511.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code511.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code511.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code511.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code511.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code511.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code511.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code511.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code511.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code511.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code511.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code511.extra 4))⟩]
private def edges511 : List (code511.Vertex × code511.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code511.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code511.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code511.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code511.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code511.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code511.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code511.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code511.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code511.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code511.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code511.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code511.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code511.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code511.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code511.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code511.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code511.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code511.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code511.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code511.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code511.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code511.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw511 : bfsCheck 15 (adjData adj511) (witnessData witness511) = true :=
  Eq.refl true
private theorem scoresRaw511 : scoresCheck 15 2 (witnessData witness511) scaled511.toList = true :=
  Eq.refl true
private theorem marginRaw511 : marginCheck 15 (adjData adj511) scaled511.toList = true :=
  Eq.refl true
private theorem increasingRaw511 : increasing (vertices511.toList.map (vertexKey code511)) = true :=
  Eq.refl true
private theorem edgesRaw511 : ((orderedEdges code511) == edges511) = true :=
  Eq.refl true
private theorem adjRaw511 :
    ((predecessorsFrom code511 vertices511 edges511).toList == adj511.toList) = true :=
  Eq.refl true

private theorem adjChecked511 :
    (letI := codeOrder code511; indexedPredecessors code511.graph) = adj511 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code511 vertices511 increasingRaw511,
    beq_iff_eq.mp edgesRaw511]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw511)

private theorem strict511 :
    4 * codeD code511 < (Fintype.card code511.Vertex - 6) * codeC code511 :=
  MostafaFinal.strict_of_compact code511 adj511 witness511 scaled511 2
    adjChecked511.symm bfsRaw511 scoresRaw511 marginRaw511

private theorem decoded511 : decodeKey 4 [19, 290, 290, 560, 820] = some code511 := by
  have hserial : serialCode code511 = [19, 290, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code511 (by decide) (by decide +kernel)

private def code512 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 2, 2, 1, 3].get⟩
private def adj512 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [7, 10, 11], [2, 7], [11, 12, 14], [4, 5], [2, 3], [2, 10], [4, 9], [4, 6], [6, 13], [12, 14], [6, 13]]
private def witness512 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 2), (5, 1), (9, 2), (6, 1), (3, 1), (5, 1), (6, 1), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 2), (4, 1), (8, 2), (5, 1), (2, 1), (4, 1), (5, 1), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 2), (3, 1), (7, 2), (4, 1), (1, 1), (3, 1), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 1), (4, 1), (0, 1), (3, 1), (6, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (0, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (3, 1), (5, 1), (1, 1), (4, 1), (7, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (7, 4), (9, 4), (4, 2), (6, 2), (2, 2), (5, 2), (8, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (3, 1), (5, 1), (1, 1), (4, 1), (7, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled512 : Vector Nat 15 := #v[0, 52, 168, 96, 188, 82, 134, 86, 132, 82, 86, 160, 24, 2, 24]
private def vertices512 : Vector code512.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code512.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code512.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code512.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code512.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code512.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code512.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code512.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code512.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code512.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code512.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code512.extra 4))⟩]
private def edges512 : List (code512.Vertex × code512.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code512.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code512.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code512.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code512.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code512.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code512.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code512.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code512.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code512.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code512.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code512.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code512.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code512.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code512.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code512.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code512.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code512.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code512.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code512.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code512.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code512.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code512.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw512 : bfsCheck 15 (adjData adj512) (witnessData witness512) = true :=
  Eq.refl true
private theorem scoresRaw512 : scoresCheck 15 4 (witnessData witness512) scaled512.toList = true :=
  Eq.refl true
private theorem marginRaw512 : marginCheck 15 (adjData adj512) scaled512.toList = true :=
  Eq.refl true
private theorem increasingRaw512 : increasing (vertices512.toList.map (vertexKey code512)) = true :=
  Eq.refl true
private theorem edgesRaw512 : ((orderedEdges code512) == edges512) = true :=
  Eq.refl true
private theorem adjRaw512 :
    ((predecessorsFrom code512 vertices512 edges512).toList == adj512.toList) = true :=
  Eq.refl true

private theorem adjChecked512 :
    (letI := codeOrder code512; indexedPredecessors code512.graph) = adj512 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code512 vertices512 increasingRaw512,
    beq_iff_eq.mp edgesRaw512]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw512)

private theorem strict512 :
    4 * codeD code512 < (Fintype.card code512.Vertex - 6) * codeC code512 :=
  MostafaFinal.strict_of_compact code512 adj512 witness512 scaled512 4
    adjChecked512.symm bfsRaw512 scoresRaw512 marginRaw512

private theorem decoded512 : decodeKey 4 [19, 290, 290, 561, 819] = some code512 := by
  have hserial : serialCode code512 = [19, 290, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code512 (by decide) (by decide +kernel)

private def code513 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 2, 3, 0, 3].get⟩
private def adj513 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [6, 7, 11], [2, 7], [4, 12, 14], [4, 5], [2, 3], [2, 10], [9, 11], [4, 10], [6, 13], [12, 14], [6, 13]]
private def witness513 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (8, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (7, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (6, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (3, 2), (5, 2), (2, 2), (4, 2), (7, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled513 : Vector Nat 15 := #v[0, 26, 86, 48, 86, 62, 67, 62, 66, 22, 22, 22, 12, 1, 12]
private def vertices513 : Vector code513.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code513.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code513.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code513.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code513.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code513.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code513.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code513.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code513.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code513.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code513.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code513.extra 4))⟩]
private def edges513 : List (code513.Vertex × code513.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code513.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code513.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code513.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code513.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code513.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code513.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code513.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code513.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code513.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code513.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code513.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code513.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code513.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code513.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code513.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code513.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code513.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code513.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code513.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code513.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code513.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code513.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw513 : bfsCheck 15 (adjData adj513) (witnessData witness513) = true :=
  Eq.refl true
private theorem scoresRaw513 : scoresCheck 15 2 (witnessData witness513) scaled513.toList = true :=
  Eq.refl true
private theorem marginRaw513 : marginCheck 15 (adjData adj513) scaled513.toList = true :=
  Eq.refl true
private theorem increasingRaw513 : increasing (vertices513.toList.map (vertexKey code513)) = true :=
  Eq.refl true
private theorem edgesRaw513 : ((orderedEdges code513) == edges513) = true :=
  Eq.refl true
private theorem adjRaw513 :
    ((predecessorsFrom code513 vertices513 edges513).toList == adj513.toList) = true :=
  Eq.refl true

private theorem adjChecked513 :
    (letI := codeOrder code513; indexedPredecessors code513.graph) = adj513 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code513 vertices513 increasingRaw513,
    beq_iff_eq.mp edgesRaw513]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw513)

private theorem strict513 :
    4 * codeD code513 < (Fintype.card code513.Vertex - 6) * codeC code513 :=
  MostafaFinal.strict_of_compact code513 adj513 witness513 scaled513 2
    adjChecked513.symm bfsRaw513 scoresRaw513 marginRaw513

private theorem decoded513 : decodeKey 4 [19, 290, 291, 560, 819] = some code513 := by
  have hserial : serialCode code513 = [19, 290, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code513 (by decide) (by decide +kernel)

private def code514 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 2, 0, 5].get⟩
private def adj514 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 8], [4, 10, 14], [3, 9], [2, 8], [4, 7], [2, 6], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness514 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 2), (4, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 2), (3, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 2), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 2), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (2, 1), (4, 2), (1, 1), (0, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 2), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (4, 2), (3, 2), (7, 2), (6, 4), (5, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 2), (4, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled514 : Vector Nat 15 := #v[0, 52, 194, 96, 204, 188, 132, 12, 14, 160, 62, 26, 8, 26, 62]
private def vertices514 : Vector code514.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code514.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code514.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code514.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code514.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code514.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code514.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code514.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code514.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code514.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code514.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code514.extra 4))⟩]
private def edges514 : List (code514.Vertex × code514.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code514.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code514.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code514.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code514.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code514.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code514.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code514.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code514.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code514.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code514.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code514.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code514.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code514.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code514.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code514.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code514.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code514.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code514.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code514.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code514.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code514.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code514.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw514 : bfsCheck 15 (adjData adj514) (witnessData witness514) = true :=
  Eq.refl true
private theorem scoresRaw514 : scoresCheck 15 4 (witnessData witness514) scaled514.toList = true :=
  Eq.refl true
private theorem marginRaw514 : marginCheck 15 (adjData adj514) scaled514.toList = true :=
  Eq.refl true
private theorem increasingRaw514 : increasing (vertices514.toList.map (vertexKey code514)) = true :=
  Eq.refl true
private theorem edgesRaw514 : ((orderedEdges code514) == edges514) = true :=
  Eq.refl true
private theorem adjRaw514 :
    ((predecessorsFrom code514 vertices514 edges514).toList == adj514.toList) = true :=
  Eq.refl true

private theorem adjChecked514 :
    (letI := codeOrder code514; indexedPredecessors code514.graph) = adj514 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code514 vertices514 increasingRaw514,
    beq_iff_eq.mp edgesRaw514]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw514)

private theorem strict514 :
    4 * codeD code514 < (Fintype.card code514.Vertex - 6) * codeC code514 :=
  MostafaFinal.strict_of_compact code514 adj514 witness514 scaled514 4
    adjChecked514.symm bfsRaw514 scoresRaw514 marginRaw514

private theorem decoded514 : decodeKey 4 [20, 288, 290, 560, 821] = some code514 := by
  have hserial : serialCode code514 = [20, 288, 290, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code514 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [19, 289, 292, 560, 819],
  [19, 290, 290, 560, 820],
  [19, 290, 290, 561, 819],
  [19, 290, 291, 560, 819],
  [20, 288, 290, 560, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code510, code511, code512, code513, code514] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded510, decoded511, decoded512, decoded513, decoded514]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict510
  · exact strict511
  · exact strict512
  · exact strict513
  · exact strict514

end ScoreK4From0510To0515
