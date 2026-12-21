/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0360To0365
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

namespace ScoreK4From0360To0365

private def code360 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 4, 4].get⟩
private def adj360 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [10, 11, 14], [1, 6], [2, 5], [2, 8], [7, 9], [8, 10], [4, 9], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness360 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (8, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (7, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (0, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (7, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (6, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (1, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (2, 1), (9, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (2, 1), (9, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (1, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled360 : Vector Nat 15 := #v[0, 14, 46, 20, 41, 2, 10, 48, 49, 48, 45, 11, 1, 1, 11]
private def vertices360 : Vector code360.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code360.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code360.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code360.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code360.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code360.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code360.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code360.extra 4))⟩]
private def edges360 : List (code360.Vertex × code360.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code360.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code360.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code360.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code360.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code360.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code360.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code360.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code360.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code360.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code360.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code360.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code360.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code360.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code360.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code360.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code360.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code360.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code360.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw360 : bfsCheck 15 (adjData adj360) (witnessData witness360) = true :=
  Eq.refl true
private theorem scoresRaw360 : scoresCheck 15 1 (witnessData witness360) scaled360.toList = true :=
  Eq.refl true
private theorem marginRaw360 : marginCheck 15 (adjData adj360) scaled360.toList = true :=
  Eq.refl true
private theorem increasingRaw360 : increasing (vertices360.toList.map (vertexKey code360)) = true :=
  Eq.refl true
private theorem edgesRaw360 : ((orderedEdges code360) == edges360) = true :=
  Eq.refl true
private theorem adjRaw360 :
    ((predecessorsFrom code360 vertices360 edges360).toList == adj360.toList) = true :=
  Eq.refl true

private theorem adjChecked360 :
    (letI := codeOrder code360; indexedPredecessors code360.graph) = adj360 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code360 vertices360 increasingRaw360,
    beq_iff_eq.mp edgesRaw360]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw360)

private theorem strict360 :
    4 * codeD code360 < (Fintype.card code360.Vertex - 6) * codeC code360 :=
  MostafaFinal.strict_of_compact code360 adj360 witness360 scaled360 1
    adjChecked360.symm bfsRaw360 scoresRaw360 marginRaw360

private theorem decoded360 : decodeKey 4 [16, 289, 290, 564, 820] = some code360 := by
  have hserial : serialCode code360 = [16, 289, 290, 564, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code360 (by decide) (by decide +kernel)

private def code361 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 5, 3].get⟩
private def adj361 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [11, 12, 14], [1, 6], [2, 5], [2, 8], [7, 9], [8, 10], [9, 11], [4, 10], [4, 13], [12, 14], [4, 13]]
private def witness361 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (9, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (10, 1), (11, 2), (10, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (8, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (6, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (7, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (0, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (8, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (7, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (1, 1), (9, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 2), (10, 2), (8, 2), (9, 2), (2, 2), (10, 2), (9, 2), (7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (1, 1), (9, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled361 : Vector Nat 15 := #v[0, 28, 92, 40, 67, 4, 20, 96, 98, 96, 90, 80, 12, 1, 12]
private def vertices361 : Vector code361.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code361.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code361.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code361.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code361.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code361.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code361.extra 4))⟩]
private def edges361 : List (code361.Vertex × code361.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code361.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code361.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code361.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code361.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code361.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code361.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code361.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code361.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code361.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code361.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code361.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code361.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code361.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code361.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code361.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code361.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code361.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw361 : bfsCheck 15 (adjData adj361) (witnessData witness361) = true :=
  Eq.refl true
private theorem scoresRaw361 : scoresCheck 15 2 (witnessData witness361) scaled361.toList = true :=
  Eq.refl true
private theorem marginRaw361 : marginCheck 15 (adjData adj361) scaled361.toList = true :=
  Eq.refl true
private theorem increasingRaw361 : increasing (vertices361.toList.map (vertexKey code361)) = true :=
  Eq.refl true
private theorem edgesRaw361 : ((orderedEdges code361) == edges361) = true :=
  Eq.refl true
private theorem adjRaw361 :
    ((predecessorsFrom code361 vertices361 edges361).toList == adj361.toList) = true :=
  Eq.refl true

private theorem adjChecked361 :
    (letI := codeOrder code361; indexedPredecessors code361.graph) = adj361 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code361 vertices361 increasingRaw361,
    beq_iff_eq.mp edgesRaw361]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw361)

private theorem strict361 :
    4 * codeD code361 < (Fintype.card code361.Vertex - 6) * codeC code361 :=
  MostafaFinal.strict_of_compact code361 adj361 witness361 scaled361 2
    adjChecked361.symm bfsRaw361 scoresRaw361 marginRaw361

private theorem decoded361 : decodeKey 4 [16, 289, 290, 565, 819] = some code361 := by
  have hserial : serialCode code361 = [16, 289, 290, 565, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code361 (by decide) (by decide +kernel)

private def code362 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 0, 7].get⟩
private def adj362 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 8, 14], [1, 6], [5, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness362 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (8, 4), (7, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (7, 2), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled362 : Vector Nat 15 := #v[0, 76, 202, 94, 214, 14, 26, 56, 88, 60, 32, 18, 32, 60, 88]
private def vertices362 : Vector code362.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code362.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code362.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code362.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code362.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code362.extra 4))⟩]
private def edges362 : List (code362.Vertex × code362.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code362.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code362.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code362.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code362.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code362.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code362.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code362.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code362.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code362.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code362.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code362.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code362.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code362.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code362.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code362.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code362.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw362 : bfsCheck 15 (adjData adj362) (witnessData witness362) = true :=
  Eq.refl true
private theorem scoresRaw362 : scoresCheck 15 4 (witnessData witness362) scaled362.toList = true :=
  Eq.refl true
private theorem marginRaw362 : marginCheck 15 (adjData adj362) scaled362.toList = true :=
  Eq.refl true
private theorem increasingRaw362 : increasing (vertices362.toList.map (vertexKey code362)) = true :=
  Eq.refl true
private theorem edgesRaw362 : ((orderedEdges code362) == edges362) = true :=
  Eq.refl true
private theorem adjRaw362 :
    ((predecessorsFrom code362 vertices362 edges362).toList == adj362.toList) = true :=
  Eq.refl true

private theorem adjChecked362 :
    (letI := codeOrder code362; indexedPredecessors code362.graph) = adj362 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code362 vertices362 increasingRaw362,
    beq_iff_eq.mp edgesRaw362]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw362)

private theorem strict362 :
    4 * codeD code362 < (Fintype.card code362.Vertex - 6) * codeC code362 :=
  MostafaFinal.strict_of_compact code362 adj362 witness362 scaled362 4
    adjChecked362.symm bfsRaw362 scoresRaw362 marginRaw362

private theorem decoded362 : decodeKey 4 [16, 289, 291, 560, 823] = some code362 := by
  have hserial : serialCode code362 = [16, 289, 291, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code362 (by decide) (by decide +kernel)

private def code363 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 1, 6].get⟩
private def adj363 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [8, 9, 14], [1, 6], [5, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness363 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (8, 2), (7, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled363 : Vector Nat 15 := #v[0, 38, 101, 47, 102, 7, 13, 28, 98, 38, 22, 6, 6, 22, 38]
private def vertices363 : Vector code363.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code363.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code363.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code363.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code363.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code363.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code363.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code363.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code363.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code363.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code363.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code363.extra 4))⟩]
private def edges363 : List (code363.Vertex × code363.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code363.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code363.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code363.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code363.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code363.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code363.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code363.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code363.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code363.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code363.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code363.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code363.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code363.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code363.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code363.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code363.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code363.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code363.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code363.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code363.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code363.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code363.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw363 : bfsCheck 15 (adjData adj363) (witnessData witness363) = true :=
  Eq.refl true
private theorem scoresRaw363 : scoresCheck 15 2 (witnessData witness363) scaled363.toList = true :=
  Eq.refl true
private theorem marginRaw363 : marginCheck 15 (adjData adj363) scaled363.toList = true :=
  Eq.refl true
private theorem increasingRaw363 : increasing (vertices363.toList.map (vertexKey code363)) = true :=
  Eq.refl true
private theorem edgesRaw363 : ((orderedEdges code363) == edges363) = true :=
  Eq.refl true
private theorem adjRaw363 :
    ((predecessorsFrom code363 vertices363 edges363).toList == adj363.toList) = true :=
  Eq.refl true

private theorem adjChecked363 :
    (letI := codeOrder code363; indexedPredecessors code363.graph) = adj363 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code363 vertices363 increasingRaw363,
    beq_iff_eq.mp edgesRaw363]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw363)

private theorem strict363 :
    4 * codeD code363 < (Fintype.card code363.Vertex - 6) * codeC code363 :=
  MostafaFinal.strict_of_compact code363 adj363 witness363 scaled363 2
    adjChecked363.symm bfsRaw363 scoresRaw363 marginRaw363

private theorem decoded363 : decodeKey 4 [16, 289, 291, 561, 822] = some code363 := by
  have hserial : serialCode code363 = [16, 289, 291, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code363 (by decide) (by decide +kernel)

private def code364 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 2, 5].get⟩
private def adj364 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [9, 10, 14], [1, 6], [5, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness364 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (6, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 2), (9, 4), (8, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled364 : Vector Nat 15 := #v[0, 76, 202, 94, 188, 14, 26, 56, 196, 192, 62, 26, 8, 26, 62]
private def vertices364 : Vector code364.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code364.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code364.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code364.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code364.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code364.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code364.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code364.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code364.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code364.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code364.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code364.extra 4))⟩]
private def edges364 : List (code364.Vertex × code364.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code364.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code364.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code364.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code364.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code364.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code364.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code364.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code364.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code364.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code364.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code364.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code364.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code364.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code364.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code364.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code364.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code364.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code364.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code364.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code364.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code364.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code364.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw364 : bfsCheck 15 (adjData adj364) (witnessData witness364) = true :=
  Eq.refl true
private theorem scoresRaw364 : scoresCheck 15 4 (witnessData witness364) scaled364.toList = true :=
  Eq.refl true
private theorem marginRaw364 : marginCheck 15 (adjData adj364) scaled364.toList = true :=
  Eq.refl true
private theorem increasingRaw364 : increasing (vertices364.toList.map (vertexKey code364)) = true :=
  Eq.refl true
private theorem edgesRaw364 : ((orderedEdges code364) == edges364) = true :=
  Eq.refl true
private theorem adjRaw364 :
    ((predecessorsFrom code364 vertices364 edges364).toList == adj364.toList) = true :=
  Eq.refl true

private theorem adjChecked364 :
    (letI := codeOrder code364; indexedPredecessors code364.graph) = adj364 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code364 vertices364 increasingRaw364,
    beq_iff_eq.mp edgesRaw364]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw364)

private theorem strict364 :
    4 * codeD code364 < (Fintype.card code364.Vertex - 6) * codeC code364 :=
  MostafaFinal.strict_of_compact code364 adj364 witness364 scaled364 4
    adjChecked364.symm bfsRaw364 scoresRaw364 marginRaw364

private theorem decoded364 : decodeKey 4 [16, 289, 291, 562, 821] = some code364 := by
  have hserial : serialCode code364 = [16, 289, 291, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code364 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 290, 564, 820],
  [16, 289, 290, 565, 819],
  [16, 289, 291, 560, 823],
  [16, 289, 291, 561, 822],
  [16, 289, 291, 562, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code360, code361, code362, code363, code364] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded360, decoded361, decoded362, decoded363, decoded364]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict360
  · exact strict361
  · exact strict362
  · exact strict363
  · exact strict364

end ScoreK4From0360To0365
