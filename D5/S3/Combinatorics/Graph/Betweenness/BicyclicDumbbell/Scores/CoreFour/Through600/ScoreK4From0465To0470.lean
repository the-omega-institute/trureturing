/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0465To0470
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

namespace ScoreK4From0465To0470

private def code465 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 4, 2, 3].get⟩
private def adj465 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 10], [11, 12, 14], [2, 7], [6, 8], [7, 9], [4, 8], [4, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness465 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (2, 2), (7, 2), (8, 4), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled465 : Vector Nat 15 := #v[0, 52, 176, 96, 218, 134, 38, 14, 20, 50, 180, 160, 24, 2, 24]
private def vertices465 : Vector code465.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code465.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code465.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code465.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code465.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code465.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code465.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code465.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code465.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code465.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code465.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code465.extra 4))⟩]
private def edges465 : List (code465.Vertex × code465.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code465.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code465.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code465.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code465.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code465.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code465.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code465.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code465.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code465.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code465.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code465.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code465.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code465.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code465.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code465.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code465.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code465.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code465.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code465.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code465.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code465.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code465.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw465 : bfsCheck 15 (adjData adj465) (witnessData witness465) = true :=
  Eq.refl true
private theorem scoresRaw465 : scoresCheck 15 4 (witnessData witness465) scaled465.toList = true :=
  Eq.refl true
private theorem marginRaw465 : marginCheck 15 (adjData adj465) scaled465.toList = true :=
  Eq.refl true
private theorem increasingRaw465 : increasing (vertices465.toList.map (vertexKey code465)) = true :=
  Eq.refl true
private theorem edgesRaw465 : ((orderedEdges code465) == edges465) = true :=
  Eq.refl true
private theorem adjRaw465 :
    ((predecessorsFrom code465 vertices465 edges465).toList == adj465.toList) = true :=
  Eq.refl true

private theorem adjChecked465 :
    (letI := codeOrder code465; indexedPredecessors code465.graph) = adj465 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code465 vertices465 increasingRaw465,
    beq_iff_eq.mp edgesRaw465]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw465)

private theorem strict465 :
    4 * codeD code465 < (Fintype.card code465.Vertex - 6) * codeC code465 :=
  MostafaFinal.strict_of_compact code465 adj465 witness465 scaled465 4
    adjChecked465.symm bfsRaw465 scoresRaw465 marginRaw465

private theorem decoded465 : decodeKey 4 [18, 288, 292, 562, 819] = some code465 := by
  have hserial : serialCode code465 = [18, 288, 292, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code465 (by decide) (by decide +kernel)

private def code466 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 5, 0, 4].get⟩
private def adj466 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 10], [4, 11, 14], [2, 7], [6, 8], [7, 9], [8, 10], [4, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness466 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled466 : Vector Nat 15 := #v[0, 13, 46, 24, 54, 41, 14, 6, 3, 8, 16, 11, 1, 1, 11]
private def vertices466 : Vector code466.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code466.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code466.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code466.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code466.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code466.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code466.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code466.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code466.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code466.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code466.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code466.extra 4))⟩]
private def edges466 : List (code466.Vertex × code466.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code466.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code466.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code466.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code466.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code466.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code466.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code466.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code466.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code466.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code466.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code466.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code466.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code466.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code466.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code466.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code466.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code466.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code466.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code466.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code466.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code466.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code466.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw466 : bfsCheck 15 (adjData adj466) (witnessData witness466) = true :=
  Eq.refl true
private theorem scoresRaw466 : scoresCheck 15 1 (witnessData witness466) scaled466.toList = true :=
  Eq.refl true
private theorem marginRaw466 : marginCheck 15 (adjData adj466) scaled466.toList = true :=
  Eq.refl true
private theorem increasingRaw466 : increasing (vertices466.toList.map (vertexKey code466)) = true :=
  Eq.refl true
private theorem edgesRaw466 : ((orderedEdges code466) == edges466) = true :=
  Eq.refl true
private theorem adjRaw466 :
    ((predecessorsFrom code466 vertices466 edges466).toList == adj466.toList) = true :=
  Eq.refl true

private theorem adjChecked466 :
    (letI := codeOrder code466; indexedPredecessors code466.graph) = adj466 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code466 vertices466 increasingRaw466,
    beq_iff_eq.mp edgesRaw466]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw466)

private theorem strict466 :
    4 * codeD code466 < (Fintype.card code466.Vertex - 6) * codeC code466 :=
  MostafaFinal.strict_of_compact code466 adj466 witness466 scaled466 1
    adjChecked466.symm bfsRaw466 scoresRaw466 marginRaw466

private theorem decoded466 : decodeKey 4 [18, 288, 293, 560, 820] = some code466 := by
  have hserial : serialCode code466 = [18, 288, 293, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code466 (by decide) (by decide +kernel)

private def code467 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 5, 1, 3].get⟩
private def adj467 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 11], [10, 12, 14], [2, 7], [6, 8], [7, 9], [8, 11], [4, 5], [4, 9], [5, 13], [12, 14], [5, 13]]
private def witness467 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 2), (6, 2), (7, 2), (7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled467 : Vector Nat 15 := #v[0, 26, 92, 48, 108, 67, 28, 12, 6, 16, 80, 32, 12, 1, 12]
private def vertices467 : Vector code467.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code467.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code467.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code467.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code467.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code467.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code467.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code467.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code467.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code467.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code467.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code467.extra 4))⟩]
private def edges467 : List (code467.Vertex × code467.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code467.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code467.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code467.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code467.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code467.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code467.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code467.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code467.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code467.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code467.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code467.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code467.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code467.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code467.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code467.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code467.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code467.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code467.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code467.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code467.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code467.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code467.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw467 : bfsCheck 15 (adjData adj467) (witnessData witness467) = true :=
  Eq.refl true
private theorem scoresRaw467 : scoresCheck 15 2 (witnessData witness467) scaled467.toList = true :=
  Eq.refl true
private theorem marginRaw467 : marginCheck 15 (adjData adj467) scaled467.toList = true :=
  Eq.refl true
private theorem increasingRaw467 : increasing (vertices467.toList.map (vertexKey code467)) = true :=
  Eq.refl true
private theorem edgesRaw467 : ((orderedEdges code467) == edges467) = true :=
  Eq.refl true
private theorem adjRaw467 :
    ((predecessorsFrom code467 vertices467 edges467).toList == adj467.toList) = true :=
  Eq.refl true

private theorem adjChecked467 :
    (letI := codeOrder code467; indexedPredecessors code467.graph) = adj467 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code467 vertices467 increasingRaw467,
    beq_iff_eq.mp edgesRaw467]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw467)

private theorem strict467 :
    4 * codeD code467 < (Fintype.card code467.Vertex - 6) * codeC code467 :=
  MostafaFinal.strict_of_compact code467 adj467 witness467 scaled467 2
    adjChecked467.symm bfsRaw467 scoresRaw467 marginRaw467

private theorem decoded467 : decodeKey 4 [18, 288, 293, 561, 819] = some code467 := by
  have hserial : serialCode code467 = [18, 288, 293, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code467 (by decide) (by decide +kernel)

private def code468 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 6, 0, 3].get⟩
private def adj468 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 14], [4, 11, 13], [2, 7], [6, 8], [7, 9], [8, 10], [9, 14], [5, 12], [11, 13], [5, 12], [4, 10]]
private def witness468 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 4), (6, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]
private def scaled468 : Vector Nat 15 := #v[0, 52, 190, 96, 208, 134, 72, 44, 24, 26, 48, 24, 2, 24, 76]
private def vertices468 : Vector code468.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code468.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code468.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code468.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code468.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code468.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code468.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code468.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code468.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code468.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code468.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code468.extra 2))⟩]
private def edges468 : List (code468.Vertex × code468.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code468.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code468.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code468.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code468.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code468.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code468.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code468.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code468.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code468.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code468.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code468.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code468.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code468.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code468.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code468.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code468.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code468.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code468.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code468.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code468.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code468.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code468.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw468 : bfsCheck 15 (adjData adj468) (witnessData witness468) = true :=
  Eq.refl true
private theorem scoresRaw468 : scoresCheck 15 4 (witnessData witness468) scaled468.toList = true :=
  Eq.refl true
private theorem marginRaw468 : marginCheck 15 (adjData adj468) scaled468.toList = true :=
  Eq.refl true
private theorem increasingRaw468 : increasing (vertices468.toList.map (vertexKey code468)) = true :=
  Eq.refl true
private theorem edgesRaw468 : ((orderedEdges code468) == edges468) = true :=
  Eq.refl true
private theorem adjRaw468 :
    ((predecessorsFrom code468 vertices468 edges468).toList == adj468.toList) = true :=
  Eq.refl true

private theorem adjChecked468 :
    (letI := codeOrder code468; indexedPredecessors code468.graph) = adj468 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code468 vertices468 increasingRaw468,
    beq_iff_eq.mp edgesRaw468]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw468)

private theorem strict468 :
    4 * codeD code468 < (Fintype.card code468.Vertex - 6) * codeC code468 :=
  MostafaFinal.strict_of_compact code468 adj468 witness468 scaled468 4
    adjChecked468.symm bfsRaw468 scoresRaw468 marginRaw468

private theorem decoded468 : decodeKey 4 [18, 288, 294, 560, 819] = some code468 := by
  have hserial : serialCode code468 = [18, 288, 294, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code468 (by decide) (by decide +kernel)

private def code469 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 0, 7].get⟩
private def adj469 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 7], [2, 4], [4, 8, 14], [2, 4], [6, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [6, 13]]
private def witness469 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (4, 1), (7, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(10, 4), (9, 4), (7, 4), (8, 4), (5, 2), (6, 2), (4, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled469 : Vector Nat 15 := #v[0, 52, 134, 96, 194, 72, 214, 72, 88, 60, 32, 18, 32, 60, 88]
private def vertices469 : Vector code469.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code469.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code469.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code469.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code469.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code469.extra 4))⟩]
private def edges469 : List (code469.Vertex × code469.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code469.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code469.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code469.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code469.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code469.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code469.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code469.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code469.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code469.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code469.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code469.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code469.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code469.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code469.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code469.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code469.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw469 : bfsCheck 15 (adjData adj469) (witnessData witness469) = true :=
  Eq.refl true
private theorem scoresRaw469 : scoresCheck 15 4 (witnessData witness469) scaled469.toList = true :=
  Eq.refl true
private theorem marginRaw469 : marginCheck 15 (adjData adj469) scaled469.toList = true :=
  Eq.refl true
private theorem increasingRaw469 : increasing (vertices469.toList.map (vertexKey code469)) = true :=
  Eq.refl true
private theorem edgesRaw469 : ((orderedEdges code469) == edges469) = true :=
  Eq.refl true
private theorem adjRaw469 :
    ((predecessorsFrom code469 vertices469 edges469).toList == adj469.toList) = true :=
  Eq.refl true

private theorem adjChecked469 :
    (letI := codeOrder code469; indexedPredecessors code469.graph) = adj469 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code469 vertices469 increasingRaw469,
    beq_iff_eq.mp edgesRaw469]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw469)

private theorem strict469 :
    4 * codeD code469 < (Fintype.card code469.Vertex - 6) * codeC code469 :=
  MostafaFinal.strict_of_compact code469 adj469 witness469 scaled469 4
    adjChecked469.symm bfsRaw469 scoresRaw469 marginRaw469

private theorem decoded469 : decodeKey 4 [18, 289, 289, 560, 823] = some code469 := by
  have hserial : serialCode code469 = [18, 289, 289, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code469 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 288, 292, 562, 819],
  [18, 288, 293, 560, 820],
  [18, 288, 293, 561, 819],
  [18, 288, 294, 560, 819],
  [18, 289, 289, 560, 823]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code465, code466, code467, code468, code469] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded465, decoded466, decoded467, decoded468, decoded469]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict465
  · exact strict466
  · exact strict467
  · exact strict468
  · exact strict469

end ScoreK4From0465To0470
