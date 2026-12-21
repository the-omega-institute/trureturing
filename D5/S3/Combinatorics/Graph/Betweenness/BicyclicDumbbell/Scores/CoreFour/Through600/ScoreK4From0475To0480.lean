/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0475To0480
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

namespace ScoreK4From0475To0480

private def code475 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 1, 5].get⟩
private def adj475 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [9, 10, 14], [2, 8], [4, 7], [4, 6], [6, 11], [10, 12], [11, 13], [12, 14], [6, 13]]
private def witness475 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 2), (6, 2), (3, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled475 : Vector Nat 15 := #v[0, 26, 68, 48, 100, 64, 94, 8, 16, 96, 31, 13, 4, 13, 31]
private def vertices475 : Vector code475.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code475.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code475.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code475.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code475.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code475.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code475.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code475.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code475.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code475.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code475.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code475.extra 4))⟩]
private def edges475 : List (code475.Vertex × code475.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code475.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code475.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code475.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code475.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code475.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code475.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code475.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code475.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code475.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code475.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code475.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code475.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code475.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code475.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code475.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code475.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code475.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code475.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code475.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code475.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code475.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code475.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw475 : bfsCheck 15 (adjData adj475) (witnessData witness475) = true :=
  Eq.refl true
private theorem scoresRaw475 : scoresCheck 15 2 (witnessData witness475) scaled475.toList = true :=
  Eq.refl true
private theorem marginRaw475 : marginCheck 15 (adjData adj475) scaled475.toList = true :=
  Eq.refl true
private theorem increasingRaw475 : increasing (vertices475.toList.map (vertexKey code475)) = true :=
  Eq.refl true
private theorem edgesRaw475 : ((orderedEdges code475) == edges475) = true :=
  Eq.refl true
private theorem adjRaw475 :
    ((predecessorsFrom code475 vertices475 edges475).toList == adj475.toList) = true :=
  Eq.refl true

private theorem adjChecked475 :
    (letI := codeOrder code475; indexedPredecessors code475.graph) = adj475 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code475 vertices475 increasingRaw475,
    beq_iff_eq.mp edgesRaw475]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw475)

private theorem strict475 :
    4 * codeD code475 < (Fintype.card code475.Vertex - 6) * codeC code475 :=
  MostafaFinal.strict_of_compact code475 adj475 witness475 scaled475 2
    adjChecked475.symm bfsRaw475 scoresRaw475 marginRaw475

private theorem decoded475 : decodeKey 4 [18, 289, 290, 561, 821] = some code475 := by
  have hserial : serialCode code475 = [18, 289, 290, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code475 (by decide) (by decide +kernel)

private def code476 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 2, 4].get⟩
private def adj476 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [10, 11, 14], [2, 8], [4, 7], [4, 10], [6, 9], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness476 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (8, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled476 : Vector Nat 15 := #v[0, 13, 34, 24, 50, 32, 41, 4, 8, 48, 45, 11, 1, 1, 11]
private def vertices476 : Vector code476.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code476.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code476.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code476.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code476.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code476.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code476.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code476.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code476.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code476.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code476.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code476.extra 4))⟩]
private def edges476 : List (code476.Vertex × code476.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code476.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code476.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code476.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code476.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code476.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code476.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code476.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code476.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code476.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code476.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code476.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code476.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code476.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code476.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code476.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code476.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code476.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code476.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code476.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code476.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code476.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code476.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw476 : bfsCheck 15 (adjData adj476) (witnessData witness476) = true :=
  Eq.refl true
private theorem scoresRaw476 : scoresCheck 15 1 (witnessData witness476) scaled476.toList = true :=
  Eq.refl true
private theorem marginRaw476 : marginCheck 15 (adjData adj476) scaled476.toList = true :=
  Eq.refl true
private theorem increasingRaw476 : increasing (vertices476.toList.map (vertexKey code476)) = true :=
  Eq.refl true
private theorem edgesRaw476 : ((orderedEdges code476) == edges476) = true :=
  Eq.refl true
private theorem adjRaw476 :
    ((predecessorsFrom code476 vertices476 edges476).toList == adj476.toList) = true :=
  Eq.refl true

private theorem adjChecked476 :
    (letI := codeOrder code476; indexedPredecessors code476.graph) = adj476 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code476 vertices476 increasingRaw476,
    beq_iff_eq.mp edgesRaw476]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw476)

private theorem strict476 :
    4 * codeD code476 < (Fintype.card code476.Vertex - 6) * codeC code476 :=
  MostafaFinal.strict_of_compact code476 adj476 witness476 scaled476 1
    adjChecked476.symm bfsRaw476 scoresRaw476 marginRaw476

private theorem decoded476 : decodeKey 4 [18, 289, 290, 562, 820] = some code476 := by
  have hserial : serialCode code476 = [18, 289, 290, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code476 (by decide) (by decide +kernel)

private def code477 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 3, 3].get⟩
private def adj477 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [11, 12, 14], [2, 8], [4, 7], [4, 10], [9, 11], [6, 10], [6, 13], [12, 14], [6, 13]]
private def witness477 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (9, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (10, 1), (11, 2), (10, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (8, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (0, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 2), (10, 2), (8, 2), (9, 2), (6, 2), (7, 2), (2, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled477 : Vector Nat 15 := #v[0, 26, 68, 48, 100, 64, 67, 8, 16, 96, 90, 80, 12, 1, 12]
private def vertices477 : Vector code477.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code477.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code477.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code477.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code477.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code477.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code477.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code477.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code477.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code477.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code477.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code477.extra 4))⟩]
private def edges477 : List (code477.Vertex × code477.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code477.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code477.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code477.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code477.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code477.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code477.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code477.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code477.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code477.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code477.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code477.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code477.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code477.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code477.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code477.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code477.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code477.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code477.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code477.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code477.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code477.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code477.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw477 : bfsCheck 15 (adjData adj477) (witnessData witness477) = true :=
  Eq.refl true
private theorem scoresRaw477 : scoresCheck 15 2 (witnessData witness477) scaled477.toList = true :=
  Eq.refl true
private theorem marginRaw477 : marginCheck 15 (adjData adj477) scaled477.toList = true :=
  Eq.refl true
private theorem increasingRaw477 : increasing (vertices477.toList.map (vertexKey code477)) = true :=
  Eq.refl true
private theorem edgesRaw477 : ((orderedEdges code477) == edges477) = true :=
  Eq.refl true
private theorem adjRaw477 :
    ((predecessorsFrom code477 vertices477 edges477).toList == adj477.toList) = true :=
  Eq.refl true

private theorem adjChecked477 :
    (letI := codeOrder code477; indexedPredecessors code477.graph) = adj477 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code477 vertices477 increasingRaw477,
    beq_iff_eq.mp edgesRaw477]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw477)

private theorem strict477 :
    4 * codeD code477 < (Fintype.card code477.Vertex - 6) * codeC code477 :=
  MostafaFinal.strict_of_compact code477 adj477 witness477 scaled477 2
    adjChecked477.symm bfsRaw477 scoresRaw477 marginRaw477

private theorem decoded477 : decodeKey 4 [18, 289, 290, 563, 819] = some code477 := by
  have hserial : serialCode code477 = [18, 289, 290, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code477 (by decide) (by decide +kernel)

private def code478 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 3, 0, 5].get⟩
private def adj478 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 10, 14], [2, 8], [7, 9], [4, 8], [6, 11], [10, 12], [11, 13], [12, 14], [6, 13]]
private def witness478 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 2), (5, 2), (3, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled478 : Vector Nat 15 := #v[0, 52, 152, 96, 206, 134, 188, 26, 26, 44, 62, 26, 8, 26, 62]
private def vertices478 : Vector code478.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code478.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code478.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code478.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code478.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code478.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code478.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code478.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code478.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code478.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code478.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code478.extra 4))⟩]
private def edges478 : List (code478.Vertex × code478.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code478.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code478.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code478.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code478.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code478.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code478.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code478.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code478.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code478.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code478.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code478.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code478.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code478.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code478.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code478.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code478.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code478.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code478.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code478.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code478.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code478.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code478.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw478 : bfsCheck 15 (adjData adj478) (witnessData witness478) = true :=
  Eq.refl true
private theorem scoresRaw478 : scoresCheck 15 4 (witnessData witness478) scaled478.toList = true :=
  Eq.refl true
private theorem marginRaw478 : marginCheck 15 (adjData adj478) scaled478.toList = true :=
  Eq.refl true
private theorem increasingRaw478 : increasing (vertices478.toList.map (vertexKey code478)) = true :=
  Eq.refl true
private theorem edgesRaw478 : ((orderedEdges code478) == edges478) = true :=
  Eq.refl true
private theorem adjRaw478 :
    ((predecessorsFrom code478 vertices478 edges478).toList == adj478.toList) = true :=
  Eq.refl true

private theorem adjChecked478 :
    (letI := codeOrder code478; indexedPredecessors code478.graph) = adj478 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code478 vertices478 increasingRaw478,
    beq_iff_eq.mp edgesRaw478]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw478)

private theorem strict478 :
    4 * codeD code478 < (Fintype.card code478.Vertex - 6) * codeC code478 :=
  MostafaFinal.strict_of_compact code478 adj478 witness478 scaled478 4
    adjChecked478.symm bfsRaw478 scoresRaw478 marginRaw478

private theorem decoded478 : decodeKey 4 [18, 289, 291, 560, 821] = some code478 := by
  have hserial : serialCode code478 = [18, 289, 291, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code478 (by decide) (by decide +kernel)

private def code479 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 3, 1, 4].get⟩
private def adj479 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 10], [2, 4], [10, 11, 14], [2, 8], [7, 9], [4, 8], [4, 6], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness479 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 2), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled479 : Vector Nat 15 := #v[0, 26, 76, 48, 103, 67, 82, 13, 13, 22, 90, 22, 2, 2, 22]
private def vertices479 : Vector code479.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code479.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code479.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code479.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code479.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code479.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code479.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code479.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code479.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code479.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code479.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code479.extra 4))⟩]
private def edges479 : List (code479.Vertex × code479.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code479.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code479.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code479.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code479.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code479.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code479.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code479.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code479.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code479.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code479.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code479.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code479.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code479.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code479.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code479.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code479.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code479.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code479.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code479.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code479.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code479.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code479.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw479 : bfsCheck 15 (adjData adj479) (witnessData witness479) = true :=
  Eq.refl true
private theorem scoresRaw479 : scoresCheck 15 2 (witnessData witness479) scaled479.toList = true :=
  Eq.refl true
private theorem marginRaw479 : marginCheck 15 (adjData adj479) scaled479.toList = true :=
  Eq.refl true
private theorem increasingRaw479 : increasing (vertices479.toList.map (vertexKey code479)) = true :=
  Eq.refl true
private theorem edgesRaw479 : ((orderedEdges code479) == edges479) = true :=
  Eq.refl true
private theorem adjRaw479 :
    ((predecessorsFrom code479 vertices479 edges479).toList == adj479.toList) = true :=
  Eq.refl true

private theorem adjChecked479 :
    (letI := codeOrder code479; indexedPredecessors code479.graph) = adj479 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code479 vertices479 increasingRaw479,
    beq_iff_eq.mp edgesRaw479]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw479)

private theorem strict479 :
    4 * codeD code479 < (Fintype.card code479.Vertex - 6) * codeC code479 :=
  MostafaFinal.strict_of_compact code479 adj479 witness479 scaled479 2
    adjChecked479.symm bfsRaw479 scoresRaw479 marginRaw479

private theorem decoded479 : decodeKey 4 [18, 289, 291, 561, 820] = some code479 := by
  have hserial : serialCode code479 = [18, 289, 291, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code479 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 289, 290, 561, 821],
  [18, 289, 290, 562, 820],
  [18, 289, 290, 563, 819],
  [18, 289, 291, 560, 821],
  [18, 289, 291, 561, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code475, code476, code477, code478, code479] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded475, decoded476, decoded477, decoded478, decoded479]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict475
  · exact strict476
  · exact strict477
  · exact strict478
  · exact strict479

end ScoreK4From0475To0480
