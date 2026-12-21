/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0340To0345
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

namespace ScoreK4From0340To0345

private def code340 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 1, 5].get⟩
private def adj340 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 9], [8, 10, 14], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [2, 7], [3, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness340 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (7, 2), (8, 2), (8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled340 : Vector Nat 15 := #v[0, 60, 108, 94, 24, 8, 6, 20, 96, 36, 31, 13, 4, 13, 31]
private def vertices340 : Vector code340.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code340.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code340.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code340.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code340.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code340.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code340.extra 4))⟩]
private def edges340 : List (code340.Vertex × code340.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code340.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code340.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code340.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code340.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code340.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code340.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code340.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code340.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code340.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code340.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code340.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code340.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code340.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code340.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code340.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code340.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code340.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw340 : bfsCheck 15 (adjData adj340) (witnessData witness340) = true :=
  Eq.refl true
private theorem scoresRaw340 : scoresCheck 15 2 (witnessData witness340) scaled340.toList = true :=
  Eq.refl true
private theorem marginRaw340 : marginCheck 15 (adjData adj340) scaled340.toList = true :=
  Eq.refl true
private theorem increasingRaw340 : increasing (vertices340.toList.map (vertexKey code340)) = true :=
  Eq.refl true
private theorem edgesRaw340 : ((orderedEdges code340) == edges340) = true :=
  Eq.refl true
private theorem adjRaw340 :
    ((predecessorsFrom code340 vertices340 edges340).toList == adj340.toList) = true :=
  Eq.refl true

private theorem adjChecked340 :
    (letI := codeOrder code340; indexedPredecessors code340.graph) = adj340 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code340 vertices340 increasingRaw340,
    beq_iff_eq.mp edgesRaw340]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw340)

private theorem strict340 :
    4 * codeD code340 < (Fintype.card code340.Vertex - 6) * codeC code340 :=
  MostafaFinal.strict_of_compact code340 adj340 witness340 scaled340 2
    adjChecked340.symm bfsRaw340 scoresRaw340 marginRaw340

private theorem decoded340 : decodeKey 4 [16, 288, 293, 561, 821] = some code340 := by
  have hserial : serialCode code340 = [16, 288, 293, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code340 (by decide) (by decide +kernel)

private def code341 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 2, 4].get⟩
private def adj341 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 10], [9, 11, 14], [1, 5], [4, 6], [5, 7], [6, 10], [2, 9], [3, 8], [2, 7], [3, 12], [11, 13], [12, 14], [3, 13]]
private def witness341 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (3, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (4, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (4, 1), (3, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled341 : Vector Nat 15 := #v[0, 30, 54, 41, 12, 4, 3, 10, 48, 45, 18, 11, 1, 1, 11]
private def vertices341 : Vector code341.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code341.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code341.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code341.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code341.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code341.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code341.extra 4))⟩]
private def edges341 : List (code341.Vertex × code341.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code341.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code341.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code341.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code341.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code341.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code341.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code341.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code341.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code341.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code341.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code341.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code341.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code341.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code341.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code341.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code341.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code341.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw341 : bfsCheck 15 (adjData adj341) (witnessData witness341) = true :=
  Eq.refl true
private theorem scoresRaw341 : scoresCheck 15 1 (witnessData witness341) scaled341.toList = true :=
  Eq.refl true
private theorem marginRaw341 : marginCheck 15 (adjData adj341) scaled341.toList = true :=
  Eq.refl true
private theorem increasingRaw341 : increasing (vertices341.toList.map (vertexKey code341)) = true :=
  Eq.refl true
private theorem edgesRaw341 : ((orderedEdges code341) == edges341) = true :=
  Eq.refl true
private theorem adjRaw341 :
    ((predecessorsFrom code341 vertices341 edges341).toList == adj341.toList) = true :=
  Eq.refl true

private theorem adjChecked341 :
    (letI := codeOrder code341; indexedPredecessors code341.graph) = adj341 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code341 vertices341 increasingRaw341,
    beq_iff_eq.mp edgesRaw341]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw341)

private theorem strict341 :
    4 * codeD code341 < (Fintype.card code341.Vertex - 6) * codeC code341 :=
  MostafaFinal.strict_of_compact code341 adj341 witness341 scaled341 1
    adjChecked341.symm bfsRaw341 scoresRaw341 marginRaw341

private theorem decoded341 : decodeKey 4 [16, 288, 293, 562, 820] = some code341 := by
  have hserial : serialCode code341 = [16, 288, 293, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code341 (by decide) (by decide +kernel)

private def code342 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 3, 3].get⟩
private def adj342 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 11], [10, 12, 14], [1, 5], [4, 6], [5, 7], [6, 11], [2, 9], [8, 10], [3, 9], [2, 7], [3, 13], [12, 14], [3, 13]]
private def witness342 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (3, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (3, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (3, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1), (4, 1), (3, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (8, 2), (9, 2), (9, 2), (8, 2), (5, 2), (4, 2), (3, 2), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1), (4, 1), (3, 1), (2, 1), (6, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled342 : Vector Nat 15 := #v[0, 60, 108, 67, 24, 8, 6, 20, 96, 90, 80, 36, 12, 1, 12]
private def vertices342 : Vector code342.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code342.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code342.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code342.extra 4))⟩]
private def edges342 : List (code342.Vertex × code342.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code342.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code342.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code342.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code342.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code342.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code342.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code342.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code342.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code342.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code342.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code342.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code342.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code342.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code342.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw342 : bfsCheck 15 (adjData adj342) (witnessData witness342) = true :=
  Eq.refl true
private theorem scoresRaw342 : scoresCheck 15 2 (witnessData witness342) scaled342.toList = true :=
  Eq.refl true
private theorem marginRaw342 : marginCheck 15 (adjData adj342) scaled342.toList = true :=
  Eq.refl true
private theorem increasingRaw342 : increasing (vertices342.toList.map (vertexKey code342)) = true :=
  Eq.refl true
private theorem edgesRaw342 : ((orderedEdges code342) == edges342) = true :=
  Eq.refl true
private theorem adjRaw342 :
    ((predecessorsFrom code342 vertices342 edges342).toList == adj342.toList) = true :=
  Eq.refl true

private theorem adjChecked342 :
    (letI := codeOrder code342; indexedPredecessors code342.graph) = adj342 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code342 vertices342 increasingRaw342,
    beq_iff_eq.mp edgesRaw342]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw342)

private theorem strict342 :
    4 * codeD code342 < (Fintype.card code342.Vertex - 6) * codeC code342 :=
  MostafaFinal.strict_of_compact code342 adj342 witness342 scaled342 2
    adjChecked342.symm bfsRaw342 scoresRaw342 marginRaw342

private theorem decoded342 : decodeKey 4 [16, 288, 293, 563, 819] = some code342 := by
  have hserial : serialCode code342 = [16, 288, 293, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code342 (by decide) (by decide +kernel)

private def code343 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 6, 0, 5].get⟩
private def adj343 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 14], [2, 9, 13], [1, 5], [4, 6], [5, 7], [6, 8], [7, 14], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12], [2, 8]]
private def witness343 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 2)], #v[(4, 1), (3, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1)]]
private def scaled343 : Vector Nat 15 := #v[0, 130, 220, 188, 64, 36, 20, 30, 56, 62, 26, 8, 26, 62, 84]
private def vertices343 : Vector code343.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code343.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code343.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code343.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code343.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code343.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code343.extra 2))⟩]
private def edges343 : List (code343.Vertex × code343.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code343.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code343.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code343.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code343.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code343.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code343.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code343.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code343.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code343.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code343.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code343.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code343.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code343.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code343.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code343.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code343.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw343 : bfsCheck 15 (adjData adj343) (witnessData witness343) = true :=
  Eq.refl true
private theorem scoresRaw343 : scoresCheck 15 4 (witnessData witness343) scaled343.toList = true :=
  Eq.refl true
private theorem marginRaw343 : marginCheck 15 (adjData adj343) scaled343.toList = true :=
  Eq.refl true
private theorem increasingRaw343 : increasing (vertices343.toList.map (vertexKey code343)) = true :=
  Eq.refl true
private theorem edgesRaw343 : ((orderedEdges code343) == edges343) = true :=
  Eq.refl true
private theorem adjRaw343 :
    ((predecessorsFrom code343 vertices343 edges343).toList == adj343.toList) = true :=
  Eq.refl true

private theorem adjChecked343 :
    (letI := codeOrder code343; indexedPredecessors code343.graph) = adj343 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code343 vertices343 increasingRaw343,
    beq_iff_eq.mp edgesRaw343]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw343)

private theorem strict343 :
    4 * codeD code343 < (Fintype.card code343.Vertex - 6) * codeC code343 :=
  MostafaFinal.strict_of_compact code343 adj343 witness343 scaled343 4
    adjChecked343.symm bfsRaw343 scoresRaw343 marginRaw343

private theorem decoded343 : decodeKey 4 [16, 288, 294, 560, 821] = some code343 := by
  have hserial : serialCode code343 = [16, 288, 294, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code343 (by decide) (by decide +kernel)

private def code344 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 6, 1, 4].get⟩
private def adj344 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 14], [8, 10, 13], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 14], [3, 11], [10, 12], [11, 13], [3, 12], [2, 9]]
private def witness344 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (4, 2)], #v[(4, 1), (3, 1), (4, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (7, 2), (8, 2), (8, 2), (7, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (2, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1)]]
private def scaled344 : Vector Nat 15 := #v[0, 65, 110, 82, 32, 18, 10, 15, 90, 28, 22, 2, 2, 22, 42]
private def vertices344 : Vector code344.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code344.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code344.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code344.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code344.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code344.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code344.extra 2))⟩]
private def edges344 : List (code344.Vertex × code344.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code344.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code344.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code344.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code344.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code344.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code344.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code344.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code344.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code344.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code344.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code344.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code344.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code344.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code344.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code344.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code344.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw344 : bfsCheck 15 (adjData adj344) (witnessData witness344) = true :=
  Eq.refl true
private theorem scoresRaw344 : scoresCheck 15 2 (witnessData witness344) scaled344.toList = true :=
  Eq.refl true
private theorem marginRaw344 : marginCheck 15 (adjData adj344) scaled344.toList = true :=
  Eq.refl true
private theorem increasingRaw344 : increasing (vertices344.toList.map (vertexKey code344)) = true :=
  Eq.refl true
private theorem edgesRaw344 : ((orderedEdges code344) == edges344) = true :=
  Eq.refl true
private theorem adjRaw344 :
    ((predecessorsFrom code344 vertices344 edges344).toList == adj344.toList) = true :=
  Eq.refl true

private theorem adjChecked344 :
    (letI := codeOrder code344; indexedPredecessors code344.graph) = adj344 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code344 vertices344 increasingRaw344,
    beq_iff_eq.mp edgesRaw344]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw344)

private theorem strict344 :
    4 * codeD code344 < (Fintype.card code344.Vertex - 6) * codeC code344 :=
  MostafaFinal.strict_of_compact code344 adj344 witness344 scaled344 2
    adjChecked344.symm bfsRaw344 scoresRaw344 marginRaw344

private theorem decoded344 : decodeKey 4 [16, 288, 294, 561, 820] = some code344 := by
  have hserial : serialCode code344 = [16, 288, 294, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code344 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 293, 561, 821],
  [16, 288, 293, 562, 820],
  [16, 288, 293, 563, 819],
  [16, 288, 294, 560, 821],
  [16, 288, 294, 561, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code340, code341, code342, code343, code344] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded340, decoded341, decoded342, decoded343, decoded344]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict340
  · exact strict341
  · exact strict342
  · exact strict343
  · exact strict344

end ScoreK4From0340To0345
