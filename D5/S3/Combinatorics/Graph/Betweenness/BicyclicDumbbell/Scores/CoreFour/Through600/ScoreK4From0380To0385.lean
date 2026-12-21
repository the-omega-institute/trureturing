/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0380To0385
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

namespace ScoreK4From0380To0385

private def code380 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 3, 4].get⟩
private def adj380 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [10, 11, 14], [2, 3], [1, 7], [2, 6], [2, 9], [8, 10], [4, 9], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness380 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (8, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (7, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (4, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (6, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (0, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (1, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (6, 1), (8, 1), (2, 1), (7, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (6, 1), (8, 1), (2, 1), (7, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (1, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled380 : Vector Nat 15 := #v[0, 30, 100, 23, 82, 37, 23, 37, 98, 96, 90, 22, 2, 2, 22]
private def vertices380 : Vector code380.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code380.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code380.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code380.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code380.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code380.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code380.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code380.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code380.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code380.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code380.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code380.extra 4))⟩]
private def edges380 : List (code380.Vertex × code380.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code380.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code380.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code380.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code380.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code380.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code380.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code380.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code380.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code380.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code380.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code380.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code380.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code380.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code380.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code380.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code380.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code380.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code380.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code380.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code380.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code380.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code380.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw380 : bfsCheck 15 (adjData adj380) (witnessData witness380) = true :=
  Eq.refl true
private theorem scoresRaw380 : scoresCheck 15 2 (witnessData witness380) scaled380.toList = true :=
  Eq.refl true
private theorem marginRaw380 : marginCheck 15 (adjData adj380) scaled380.toList = true :=
  Eq.refl true
private theorem increasingRaw380 : increasing (vertices380.toList.map (vertexKey code380)) = true :=
  Eq.refl true
private theorem edgesRaw380 : ((orderedEdges code380) == edges380) = true :=
  Eq.refl true
private theorem adjRaw380 :
    ((predecessorsFrom code380 vertices380 edges380).toList == adj380.toList) = true :=
  Eq.refl true

private theorem adjChecked380 :
    (letI := codeOrder code380; indexedPredecessors code380.graph) = adj380 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code380 vertices380 increasingRaw380,
    beq_iff_eq.mp edgesRaw380]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw380)

private theorem strict380 :
    4 * codeD code380 < (Fintype.card code380.Vertex - 6) * codeC code380 :=
  MostafaFinal.strict_of_compact code380 adj380 witness380 scaled380 2
    adjChecked380.symm bfsRaw380 scoresRaw380 marginRaw380

private theorem decoded380 : decodeKey 4 [16, 290, 290, 563, 820] = some code380 := by
  have hserial : serialCode code380 = [16, 290, 290, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code380 (by decide) (by decide +kernel)

private def code381 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 4, 3].get⟩
private def adj381 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [11, 12, 14], [2, 3], [1, 7], [2, 6], [2, 9], [8, 10], [9, 11], [4, 10], [4, 13], [12, 14], [4, 13]]
private def witness381 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (9, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (8, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (5, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (7, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (0, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (6, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (7, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (6, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (6, 1), (8, 1), (1, 1), (7, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (7, 2), (9, 2), (2, 2), (8, 2), (9, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (6, 1), (8, 1), (1, 1), (7, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled381 : Vector Nat 15 := #v[0, 60, 200, 46, 134, 74, 46, 74, 196, 192, 180, 160, 24, 2, 24]
private def vertices381 : Vector code381.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code381.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code381.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code381.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code381.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code381.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code381.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code381.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code381.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code381.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code381.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code381.extra 4))⟩]
private def edges381 : List (code381.Vertex × code381.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code381.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code381.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code381.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code381.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code381.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code381.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code381.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code381.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code381.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code381.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code381.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code381.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code381.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code381.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code381.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code381.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code381.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code381.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code381.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code381.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code381.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code381.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw381 : bfsCheck 15 (adjData adj381) (witnessData witness381) = true :=
  Eq.refl true
private theorem scoresRaw381 : scoresCheck 15 4 (witnessData witness381) scaled381.toList = true :=
  Eq.refl true
private theorem marginRaw381 : marginCheck 15 (adjData adj381) scaled381.toList = true :=
  Eq.refl true
private theorem increasingRaw381 : increasing (vertices381.toList.map (vertexKey code381)) = true :=
  Eq.refl true
private theorem edgesRaw381 : ((orderedEdges code381) == edges381) = true :=
  Eq.refl true
private theorem adjRaw381 :
    ((predecessorsFrom code381 vertices381 edges381).toList == adj381.toList) = true :=
  Eq.refl true

private theorem adjChecked381 :
    (letI := codeOrder code381; indexedPredecessors code381.graph) = adj381 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code381 vertices381 increasingRaw381,
    beq_iff_eq.mp edgesRaw381]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw381)

private theorem strict381 :
    4 * codeD code381 < (Fintype.card code381.Vertex - 6) * codeC code381 :=
  MostafaFinal.strict_of_compact code381 adj381 witness381 scaled381 4
    adjChecked381.symm bfsRaw381 scoresRaw381 marginRaw381

private theorem decoded381 : decodeKey 4 [16, 290, 290, 564, 819] = some code381 := by
  have hserial : serialCode code381 = [16, 290, 290, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code381 (by decide) (by decide +kernel)

private def code382 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 0, 6].get⟩
private def adj382 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 9, 14], [2, 3], [1, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness382 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (5, 1), (7, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled382 : Vector Nat 15 := #v[0, 16, 52, 19, 51, 25, 5, 11, 17, 19, 11, 3, 3, 11, 19]
private def vertices382 : Vector code382.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code382.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code382.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code382.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code382.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code382.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code382.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code382.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code382.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code382.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code382.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code382.extra 4))⟩]
private def edges382 : List (code382.Vertex × code382.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code382.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code382.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code382.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code382.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code382.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code382.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code382.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code382.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code382.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code382.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code382.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code382.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code382.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code382.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code382.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code382.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code382.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code382.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code382.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code382.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code382.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code382.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw382 : bfsCheck 15 (adjData adj382) (witnessData witness382) = true :=
  Eq.refl true
private theorem scoresRaw382 : scoresCheck 15 1 (witnessData witness382) scaled382.toList = true :=
  Eq.refl true
private theorem marginRaw382 : marginCheck 15 (adjData adj382) scaled382.toList = true :=
  Eq.refl true
private theorem increasingRaw382 : increasing (vertices382.toList.map (vertexKey code382)) = true :=
  Eq.refl true
private theorem edgesRaw382 : ((orderedEdges code382) == edges382) = true :=
  Eq.refl true
private theorem adjRaw382 :
    ((predecessorsFrom code382 vertices382 edges382).toList == adj382.toList) = true :=
  Eq.refl true

private theorem adjChecked382 :
    (letI := codeOrder code382; indexedPredecessors code382.graph) = adj382 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code382 vertices382 increasingRaw382,
    beq_iff_eq.mp edgesRaw382]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw382)

private theorem strict382 :
    4 * codeD code382 < (Fintype.card code382.Vertex - 6) * codeC code382 :=
  MostafaFinal.strict_of_compact code382 adj382 witness382 scaled382 1
    adjChecked382.symm bfsRaw382 scoresRaw382 marginRaw382

private theorem decoded382 : decodeKey 4 [16, 290, 291, 560, 822] = some code382 := by
  have hserial : serialCode code382 = [16, 290, 291, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code382 (by decide) (by decide +kernel)

private def code383 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 1, 5].get⟩
private def adj383 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [9, 10, 14], [2, 3], [1, 7], [6, 8], [2, 7], [2, 4], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness383 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 2), (6, 2), (8, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled383 : Vector Nat 15 := #v[0, 32, 104, 38, 94, 50, 10, 22, 34, 96, 31, 13, 4, 13, 31]
private def vertices383 : Vector code383.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code383.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code383.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code383.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code383.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code383.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code383.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code383.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code383.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code383.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code383.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code383.extra 4))⟩]
private def edges383 : List (code383.Vertex × code383.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code383.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code383.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code383.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code383.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code383.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code383.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code383.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code383.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code383.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code383.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code383.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code383.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code383.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code383.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code383.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code383.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code383.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code383.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code383.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code383.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code383.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code383.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw383 : bfsCheck 15 (adjData adj383) (witnessData witness383) = true :=
  Eq.refl true
private theorem scoresRaw383 : scoresCheck 15 2 (witnessData witness383) scaled383.toList = true :=
  Eq.refl true
private theorem marginRaw383 : marginCheck 15 (adjData adj383) scaled383.toList = true :=
  Eq.refl true
private theorem increasingRaw383 : increasing (vertices383.toList.map (vertexKey code383)) = true :=
  Eq.refl true
private theorem edgesRaw383 : ((orderedEdges code383) == edges383) = true :=
  Eq.refl true
private theorem adjRaw383 :
    ((predecessorsFrom code383 vertices383 edges383).toList == adj383.toList) = true :=
  Eq.refl true

private theorem adjChecked383 :
    (letI := codeOrder code383; indexedPredecessors code383.graph) = adj383 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code383 vertices383 increasingRaw383,
    beq_iff_eq.mp edgesRaw383]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw383)

private theorem strict383 :
    4 * codeD code383 < (Fintype.card code383.Vertex - 6) * codeC code383 :=
  MostafaFinal.strict_of_compact code383 adj383 witness383 scaled383 2
    adjChecked383.symm bfsRaw383 scoresRaw383 marginRaw383

private theorem decoded383 : decodeKey 4 [16, 290, 291, 561, 821] = some code383 := by
  have hserial : serialCode code383 = [16, 290, 291, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code383 (by decide) (by decide +kernel)

private def code384 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 2, 4].get⟩
private def adj384 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [10, 11, 14], [2, 3], [1, 7], [6, 8], [2, 7], [2, 10], [4, 9], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness384 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (6, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (2, 1), (6, 1), (8, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (2, 1), (6, 1), (8, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled384 : Vector Nat 15 := #v[0, 16, 52, 19, 41, 25, 5, 11, 17, 48, 45, 11, 1, 1, 11]
private def vertices384 : Vector code384.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code384.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code384.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code384.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code384.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code384.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code384.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code384.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code384.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code384.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code384.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code384.extra 4))⟩]
private def edges384 : List (code384.Vertex × code384.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code384.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code384.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code384.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code384.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code384.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code384.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code384.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code384.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code384.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code384.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code384.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code384.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code384.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code384.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code384.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code384.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code384.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code384.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code384.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code384.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code384.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code384.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw384 : bfsCheck 15 (adjData adj384) (witnessData witness384) = true :=
  Eq.refl true
private theorem scoresRaw384 : scoresCheck 15 1 (witnessData witness384) scaled384.toList = true :=
  Eq.refl true
private theorem marginRaw384 : marginCheck 15 (adjData adj384) scaled384.toList = true :=
  Eq.refl true
private theorem increasingRaw384 : increasing (vertices384.toList.map (vertexKey code384)) = true :=
  Eq.refl true
private theorem edgesRaw384 : ((orderedEdges code384) == edges384) = true :=
  Eq.refl true
private theorem adjRaw384 :
    ((predecessorsFrom code384 vertices384 edges384).toList == adj384.toList) = true :=
  Eq.refl true

private theorem adjChecked384 :
    (letI := codeOrder code384; indexedPredecessors code384.graph) = adj384 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code384 vertices384 increasingRaw384,
    beq_iff_eq.mp edgesRaw384]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw384)

private theorem strict384 :
    4 * codeD code384 < (Fintype.card code384.Vertex - 6) * codeC code384 :=
  MostafaFinal.strict_of_compact code384 adj384 witness384 scaled384 1
    adjChecked384.symm bfsRaw384 scoresRaw384 marginRaw384

private theorem decoded384 : decodeKey 4 [16, 290, 291, 562, 820] = some code384 := by
  have hserial : serialCode code384 = [16, 290, 291, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code384 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 290, 290, 563, 820],
  [16, 290, 290, 564, 819],
  [16, 290, 291, 560, 822],
  [16, 290, 291, 561, 821],
  [16, 290, 291, 562, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code380, code381, code382, code383, code384] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded380, decoded381, decoded382, decoded383, decoded384]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict380
  · exact strict381
  · exact strict382
  · exact strict383
  · exact strict384

end ScoreK4From0380To0385
