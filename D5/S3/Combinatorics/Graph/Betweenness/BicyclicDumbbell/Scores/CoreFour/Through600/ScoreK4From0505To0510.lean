/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0505To0510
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

namespace ScoreK4From0505To0510

private def code505 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 2, 0, 5].get⟩
private def adj505 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 10, 14], [2, 3], [2, 9], [4, 8], [6, 11], [10, 12], [11, 13], [12, 14], [6, 13]]
private def witness505 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (2, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 2), (5, 2), (3, 2), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (2, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled505 : Vector Nat 15 := #v[0, 26, 82, 48, 98, 70, 94, 66, 10, 14, 31, 13, 4, 13, 31]
private def vertices505 : Vector code505.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code505.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code505.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code505.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code505.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code505.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code505.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code505.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code505.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code505.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code505.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code505.extra 4))⟩]
private def edges505 : List (code505.Vertex × code505.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code505.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code505.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code505.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code505.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code505.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code505.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code505.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code505.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code505.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code505.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code505.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code505.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code505.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code505.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code505.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code505.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code505.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code505.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code505.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code505.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code505.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code505.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw505 : bfsCheck 15 (adjData adj505) (witnessData witness505) = true :=
  Eq.refl true
private theorem scoresRaw505 : scoresCheck 15 2 (witnessData witness505) scaled505.toList = true :=
  Eq.refl true
private theorem marginRaw505 : marginCheck 15 (adjData adj505) scaled505.toList = true :=
  Eq.refl true
private theorem increasingRaw505 : increasing (vertices505.toList.map (vertexKey code505)) = true :=
  Eq.refl true
private theorem edgesRaw505 : ((orderedEdges code505) == edges505) = true :=
  Eq.refl true
private theorem adjRaw505 :
    ((predecessorsFrom code505 vertices505 edges505).toList == adj505.toList) = true :=
  Eq.refl true

private theorem adjChecked505 :
    (letI := codeOrder code505; indexedPredecessors code505.graph) = adj505 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code505 vertices505 increasingRaw505,
    beq_iff_eq.mp edgesRaw505]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw505)

private theorem strict505 :
    4 * codeD code505 < (Fintype.card code505.Vertex - 6) * codeC code505 :=
  MostafaFinal.strict_of_compact code505 adj505 witness505 scaled505 2
    adjChecked505.symm bfsRaw505 scoresRaw505 marginRaw505

private theorem decoded505 : decodeKey 4 [19, 289, 290, 560, 821] = some code505 := by
  have hserial : serialCode code505 = [19, 289, 290, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code505 (by decide) (by decide +kernel)

private def code506 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 2, 1, 4].get⟩
private def adj506 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 10], [2, 4], [10, 11, 14], [2, 3], [2, 9], [4, 8], [4, 6], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness506 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (8, 1), (3, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 1), (2, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (6, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (0, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (1, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (6, 1), (8, 1), (4, 1), (5, 1), (2, 1), (7, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (6, 1), (8, 1), (4, 1), (5, 1), (2, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (1, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled506 : Vector Nat 15 := #v[0, 13, 41, 24, 49, 35, 41, 33, 5, 7, 45, 11, 1, 1, 11]
private def vertices506 : Vector code506.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code506.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code506.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code506.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code506.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code506.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code506.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code506.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code506.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code506.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code506.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code506.extra 4))⟩]
private def edges506 : List (code506.Vertex × code506.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code506.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code506.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code506.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code506.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code506.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code506.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code506.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code506.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code506.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code506.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code506.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code506.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code506.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code506.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code506.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code506.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code506.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code506.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code506.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code506.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code506.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code506.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw506 : bfsCheck 15 (adjData adj506) (witnessData witness506) = true :=
  Eq.refl true
private theorem scoresRaw506 : scoresCheck 15 1 (witnessData witness506) scaled506.toList = true :=
  Eq.refl true
private theorem marginRaw506 : marginCheck 15 (adjData adj506) scaled506.toList = true :=
  Eq.refl true
private theorem increasingRaw506 : increasing (vertices506.toList.map (vertexKey code506)) = true :=
  Eq.refl true
private theorem edgesRaw506 : ((orderedEdges code506) == edges506) = true :=
  Eq.refl true
private theorem adjRaw506 :
    ((predecessorsFrom code506 vertices506 edges506).toList == adj506.toList) = true :=
  Eq.refl true

private theorem adjChecked506 :
    (letI := codeOrder code506; indexedPredecessors code506.graph) = adj506 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code506 vertices506 increasingRaw506,
    beq_iff_eq.mp edgesRaw506]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw506)

private theorem strict506 :
    4 * codeD code506 < (Fintype.card code506.Vertex - 6) * codeC code506 :=
  MostafaFinal.strict_of_compact code506 adj506 witness506 scaled506 1
    adjChecked506.symm bfsRaw506 scoresRaw506 marginRaw506

private theorem decoded506 : decodeKey 4 [19, 289, 290, 561, 820] = some code506 := by
  have hserial : serialCode code506 = [19, 289, 290, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code506 (by decide) (by decide +kernel)

private def code507 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 2, 2, 3].get⟩
private def adj507 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 10], [2, 4], [11, 12, 14], [2, 3], [2, 9], [4, 8], [4, 11], [6, 10], [6, 13], [12, 14], [6, 13]]
private def witness507 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (9, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (10, 1), (11, 2), (10, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (8, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (7, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (0, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 1), (9, 1), (6, 1), (8, 1), (4, 1), (5, 1), (1, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 2), (10, 2), (7, 2), (9, 2), (5, 2), (6, 2), (2, 2), (8, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (6, 1), (8, 1), (4, 1), (5, 1), (1, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled507 : Vector Nat 15 := #v[0, 26, 82, 48, 98, 70, 67, 66, 10, 14, 90, 80, 12, 1, 12]
private def vertices507 : Vector code507.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code507.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code507.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code507.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code507.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code507.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code507.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code507.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code507.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code507.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code507.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code507.extra 4))⟩]
private def edges507 : List (code507.Vertex × code507.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code507.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code507.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code507.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code507.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code507.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code507.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code507.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code507.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code507.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code507.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code507.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code507.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code507.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code507.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code507.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code507.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code507.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code507.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code507.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code507.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code507.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code507.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw507 : bfsCheck 15 (adjData adj507) (witnessData witness507) = true :=
  Eq.refl true
private theorem scoresRaw507 : scoresCheck 15 2 (witnessData witness507) scaled507.toList = true :=
  Eq.refl true
private theorem marginRaw507 : marginCheck 15 (adjData adj507) scaled507.toList = true :=
  Eq.refl true
private theorem increasingRaw507 : increasing (vertices507.toList.map (vertexKey code507)) = true :=
  Eq.refl true
private theorem edgesRaw507 : ((orderedEdges code507) == edges507) = true :=
  Eq.refl true
private theorem adjRaw507 :
    ((predecessorsFrom code507 vertices507 edges507).toList == adj507.toList) = true :=
  Eq.refl true

private theorem adjChecked507 :
    (letI := codeOrder code507; indexedPredecessors code507.graph) = adj507 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code507 vertices507 increasingRaw507,
    beq_iff_eq.mp edgesRaw507]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw507)

private theorem strict507 :
    4 * codeD code507 < (Fintype.card code507.Vertex - 6) * codeC code507 :=
  MostafaFinal.strict_of_compact code507 adj507 witness507 scaled507 2
    adjChecked507.symm bfsRaw507 scoresRaw507 marginRaw507

private theorem decoded507 : decodeKey 4 [19, 289, 290, 562, 819] = some code507 := by
  have hserial : serialCode code507 = [19, 289, 290, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code507 (by decide) (by decide +kernel)

private def code508 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 3, 0, 4].get⟩
private def adj508 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 10], [2, 4], [4, 11, 14], [2, 3], [2, 9], [8, 10], [4, 9], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness508 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 2), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (2, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled508 : Vector Nat 15 := #v[0, 26, 89, 48, 98, 71, 82, 66, 16, 13, 19, 22, 2, 2, 22]
private def vertices508 : Vector code508.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code508.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code508.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code508.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code508.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code508.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code508.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code508.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code508.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code508.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code508.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code508.extra 4))⟩]
private def edges508 : List (code508.Vertex × code508.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code508.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code508.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code508.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code508.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code508.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code508.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code508.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code508.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code508.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code508.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code508.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code508.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code508.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code508.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code508.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code508.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code508.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code508.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code508.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code508.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code508.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code508.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw508 : bfsCheck 15 (adjData adj508) (witnessData witness508) = true :=
  Eq.refl true
private theorem scoresRaw508 : scoresCheck 15 2 (witnessData witness508) scaled508.toList = true :=
  Eq.refl true
private theorem marginRaw508 : marginCheck 15 (adjData adj508) scaled508.toList = true :=
  Eq.refl true
private theorem increasingRaw508 : increasing (vertices508.toList.map (vertexKey code508)) = true :=
  Eq.refl true
private theorem edgesRaw508 : ((orderedEdges code508) == edges508) = true :=
  Eq.refl true
private theorem adjRaw508 :
    ((predecessorsFrom code508 vertices508 edges508).toList == adj508.toList) = true :=
  Eq.refl true

private theorem adjChecked508 :
    (letI := codeOrder code508; indexedPredecessors code508.graph) = adj508 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code508 vertices508 increasingRaw508,
    beq_iff_eq.mp edgesRaw508]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw508)

private theorem strict508 :
    4 * codeD code508 < (Fintype.card code508.Vertex - 6) * codeC code508 :=
  MostafaFinal.strict_of_compact code508 adj508 witness508 scaled508 2
    adjChecked508.symm bfsRaw508 scoresRaw508 marginRaw508

private theorem decoded508 : decodeKey 4 [19, 289, 291, 560, 820] = some code508 := by
  have hserial : serialCode code508 = [19, 289, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code508 (by decide) (by decide +kernel)

private def code509 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 3, 1, 3].get⟩
private def adj509 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 10, 11], [2, 4], [11, 12, 14], [2, 3], [2, 9], [8, 10], [4, 9], [4, 6], [6, 13], [12, 14], [6, 13]]
private def witness509 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (8, 1), (3, 1), (5, 1), (6, 1), (7, 2), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 1), (2, 1), (4, 1), (5, 1), (6, 2), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (6, 1), (1, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 2), (5, 2), (2, 2), (7, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled509 : Vector Nat 15 := #v[0, 52, 178, 96, 196, 142, 134, 132, 32, 26, 38, 160, 24, 2, 24]
private def vertices509 : Vector code509.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code509.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code509.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code509.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code509.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code509.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code509.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code509.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code509.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code509.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code509.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code509.extra 4))⟩]
private def edges509 : List (code509.Vertex × code509.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code509.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code509.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code509.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code509.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code509.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code509.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code509.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code509.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code509.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code509.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code509.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code509.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code509.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code509.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code509.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code509.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code509.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code509.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code509.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code509.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code509.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code509.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw509 : bfsCheck 15 (adjData adj509) (witnessData witness509) = true :=
  Eq.refl true
private theorem scoresRaw509 : scoresCheck 15 4 (witnessData witness509) scaled509.toList = true :=
  Eq.refl true
private theorem marginRaw509 : marginCheck 15 (adjData adj509) scaled509.toList = true :=
  Eq.refl true
private theorem increasingRaw509 : increasing (vertices509.toList.map (vertexKey code509)) = true :=
  Eq.refl true
private theorem edgesRaw509 : ((orderedEdges code509) == edges509) = true :=
  Eq.refl true
private theorem adjRaw509 :
    ((predecessorsFrom code509 vertices509 edges509).toList == adj509.toList) = true :=
  Eq.refl true

private theorem adjChecked509 :
    (letI := codeOrder code509; indexedPredecessors code509.graph) = adj509 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code509 vertices509 increasingRaw509,
    beq_iff_eq.mp edgesRaw509]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw509)

private theorem strict509 :
    4 * codeD code509 < (Fintype.card code509.Vertex - 6) * codeC code509 :=
  MostafaFinal.strict_of_compact code509 adj509 witness509 scaled509 4
    adjChecked509.symm bfsRaw509 scoresRaw509 marginRaw509

private theorem decoded509 : decodeKey 4 [19, 289, 291, 561, 819] = some code509 := by
  have hserial : serialCode code509 = [19, 289, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code509 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [19, 289, 290, 560, 821],
  [19, 289, 290, 561, 820],
  [19, 289, 290, 562, 819],
  [19, 289, 291, 560, 820],
  [19, 289, 291, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code505, code506, code507, code508, code509] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded505, decoded506, decoded507, decoded508, decoded509]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict505
  · exact strict506
  · exact strict507
  · exact strict508
  · exact strict509

end ScoreK4From0505To0510
