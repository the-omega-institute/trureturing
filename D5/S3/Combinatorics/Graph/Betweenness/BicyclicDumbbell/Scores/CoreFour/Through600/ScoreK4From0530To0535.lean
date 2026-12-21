/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0530To0535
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

namespace ScoreK4From0530To0535

private def code530 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[5, 1, 1, 0, 4].get⟩
private def adj530 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 8], [2, 4], [4, 11, 14], [3, 9], [2, 4], [7, 10], [2, 9], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness530 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 2), (7, 1), (9, 2), (3, 1), (7, 1), (4, 1), (5, 1), (10, 2), (11, 2), (11, 2), (10, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 2), (6, 1), (8, 2), (2, 1), (6, 1), (3, 1), (4, 1), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 2), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 2), (5, 1), (7, 2), (1, 1), (5, 1), (2, 1), (3, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (0, 1), (1, 1), (1, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (0, 1), (6, 2), (2, 1), (5, 2), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (6, 2), (0, 1), (4, 1), (1, 1), (2, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (5, 2), (1, 1), (3, 1), (0, 1), (1, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (2, 1), (3, 1), (1, 1), (7, 2), (3, 1), (6, 2), (5, 2), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(11, 2), (10, 2), (5, 2), (9, 2), (3, 1), (4, 1), (2, 1), (8, 2), (4, 1), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(11, 2), (10, 2), (5, 2), (9, 2), (3, 1), (4, 1), (2, 1), (8, 2), (4, 1), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (2, 1), (3, 1), (1, 1), (7, 2), (3, 1), (6, 2), (5, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled530 : Vector Nat 15 := #v[0, 26, 97, 48, 91, 42, 82, 66, 42, 80, 90, 22, 2, 2, 22]
private def vertices530 : Vector code530.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code530.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code530.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code530.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code530.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code530.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code530.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code530.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code530.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code530.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code530.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code530.extra 4))⟩]
private def edges530 : List (code530.Vertex × code530.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code530.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code530.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code530.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code530.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code530.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code530.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code530.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code530.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code530.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code530.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code530.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code530.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code530.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code530.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code530.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code530.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code530.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code530.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code530.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code530.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code530.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code530.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw530 : bfsCheck 15 (adjData adj530) (witnessData witness530) = true :=
  Eq.refl true
private theorem scoresRaw530 : scoresCheck 15 2 (witnessData witness530) scaled530.toList = true :=
  Eq.refl true
private theorem marginRaw530 : marginCheck 15 (adjData adj530) scaled530.toList = true :=
  Eq.refl true
private theorem increasingRaw530 : increasing (vertices530.toList.map (vertexKey code530)) = true :=
  Eq.refl true
private theorem edgesRaw530 : ((orderedEdges code530) == edges530) = true :=
  Eq.refl true
private theorem adjRaw530 :
    ((predecessorsFrom code530 vertices530 edges530).toList == adj530.toList) = true :=
  Eq.refl true

private theorem adjChecked530 :
    (letI := codeOrder code530; indexedPredecessors code530.graph) = adj530 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code530 vertices530 increasingRaw530,
    beq_iff_eq.mp edgesRaw530]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw530)

private theorem strict530 :
    4 * codeD code530 < (Fintype.card code530.Vertex - 6) * codeC code530 :=
  MostafaFinal.strict_of_compact code530 adj530 witness530 scaled530 2
    adjChecked530.symm bfsRaw530 scoresRaw530 marginRaw530

private theorem decoded530 : decodeKey 4 [21, 289, 289, 560, 820] = some code530 := by
  have hserial : serialCode code530 = [21, 289, 289, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code530 (by decide) (by decide +kernel)

private def code531 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[5, 1, 1, 1, 3].get⟩
private def adj531 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 8, 10], [2, 4], [10, 12, 14], [3, 9], [2, 4], [7, 11], [4, 6], [2, 9], [6, 13], [12, 14], [6, 13]]
private def witness531 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 2), (7, 1), (10, 2), (3, 1), (7, 1), (4, 1), (9, 2), (5, 1), (11, 2), (12, 4), (11, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 2), (6, 1), (9, 2), (2, 1), (6, 1), (3, 1), (8, 2), (4, 1), (10, 2), (11, 4), (10, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 2), (1, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 2), (5, 1), (8, 2), (1, 1), (5, 1), (2, 1), (7, 2), (3, 1), (9, 2), (10, 4), (9, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (0, 1), (1, 1), (2, 1), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (3, 1), (4, 1), (2, 2), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (2, 1), (3, 1), (0, 1), (7, 2), (3, 1), (6, 2), (1, 1), (5, 2), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (7, 2), (0, 1), (4, 1), (1, 1), (6, 2), (2, 1), (8, 2), (9, 4), (8, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (3, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (6, 2), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (0, 1), (4, 2), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 2), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (6, 2), (7, 4), (6, 2)], #v[(11, 2), (10, 2), (5, 2), (9, 2), (3, 1), (4, 1), (1, 1), (8, 2), (4, 1), (7, 2), (2, 1), (6, 2), (0, 1), (1, 1), (2, 2)], #v[(12, 4), (11, 4), (6, 4), (10, 4), (4, 2), (5, 2), (2, 2), (9, 4), (5, 2), (8, 4), (3, 2), (7, 4), (1, 1), (0, 1), (1, 1)], #v[(11, 2), (10, 2), (5, 2), (9, 2), (3, 1), (4, 1), (1, 1), (8, 2), (4, 1), (7, 2), (2, 1), (6, 2), (2, 2), (1, 1), (0, 1)]]
private def scaled531 : Vector Nat 15 := #v[0, 52, 194, 96, 182, 84, 134, 132, 84, 160, 160, 180, 24, 2, 24]
private def vertices531 : Vector code531.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code531.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code531.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code531.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code531.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code531.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code531.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code531.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code531.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code531.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code531.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code531.extra 4))⟩]
private def edges531 : List (code531.Vertex × code531.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code531.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code531.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code531.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code531.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code531.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code531.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code531.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code531.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code531.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code531.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code531.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code531.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code531.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code531.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code531.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code531.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code531.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code531.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code531.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code531.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code531.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code531.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw531 : bfsCheck 15 (adjData adj531) (witnessData witness531) = true :=
  Eq.refl true
private theorem scoresRaw531 : scoresCheck 15 4 (witnessData witness531) scaled531.toList = true :=
  Eq.refl true
private theorem marginRaw531 : marginCheck 15 (adjData adj531) scaled531.toList = true :=
  Eq.refl true
private theorem increasingRaw531 : increasing (vertices531.toList.map (vertexKey code531)) = true :=
  Eq.refl true
private theorem edgesRaw531 : ((orderedEdges code531) == edges531) = true :=
  Eq.refl true
private theorem adjRaw531 :
    ((predecessorsFrom code531 vertices531 edges531).toList == adj531.toList) = true :=
  Eq.refl true

private theorem adjChecked531 :
    (letI := codeOrder code531; indexedPredecessors code531.graph) = adj531 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code531 vertices531 increasingRaw531,
    beq_iff_eq.mp edgesRaw531]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw531)

private theorem strict531 :
    4 * codeD code531 < (Fintype.card code531.Vertex - 6) * codeC code531 :=
  MostafaFinal.strict_of_compact code531 adj531 witness531 scaled531 4
    adjChecked531.symm bfsRaw531 scoresRaw531 marginRaw531

private theorem decoded531 : decodeKey 4 [21, 289, 289, 561, 819] = some code531 := by
  have hserial : serialCode code531 = [21, 289, 289, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code531 (by decide) (by decide +kernel)

private def code532 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[5, 1, 2, 0, 3].get⟩
private def adj532 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 6, 9], [2, 4], [4, 12, 14], [3, 10], [2, 9], [4, 8], [7, 11], [2, 10], [6, 13], [12, 14], [6, 13]]
private def witness532 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (9, 1), (3, 1), (7, 1), (8, 1), (4, 1), (5, 1), (10, 1), (11, 2), (10, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (8, 1), (2, 1), (6, 1), (7, 1), (3, 1), (4, 1), (9, 1), (10, 2), (9, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (7, 1), (1, 1), (5, 1), (6, 1), (2, 1), (3, 1), (8, 1), (9, 2), (8, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (0, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (0, 1), (4, 1), (5, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (2, 1), (3, 1), (1, 1), (7, 1), (4, 1), (3, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 2), (10, 2), (5, 2), (9, 2), (3, 2), (4, 2), (2, 2), (8, 2), (5, 2), (4, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (2, 1), (3, 1), (1, 1), (7, 1), (4, 1), (3, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled532 : Vector Nat 15 := #v[0, 26, 98, 48, 82, 70, 67, 66, 14, 10, 80, 90, 12, 1, 12]
private def vertices532 : Vector code532.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code532.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code532.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code532.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code532.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code532.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code532.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code532.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code532.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code532.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code532.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code532.extra 4))⟩]
private def edges532 : List (code532.Vertex × code532.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code532.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code532.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code532.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code532.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code532.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code532.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code532.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code532.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code532.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code532.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code532.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code532.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code532.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code532.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code532.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code532.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code532.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code532.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code532.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code532.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code532.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code532.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw532 : bfsCheck 15 (adjData adj532) (witnessData witness532) = true :=
  Eq.refl true
private theorem scoresRaw532 : scoresCheck 15 2 (witnessData witness532) scaled532.toList = true :=
  Eq.refl true
private theorem marginRaw532 : marginCheck 15 (adjData adj532) scaled532.toList = true :=
  Eq.refl true
private theorem increasingRaw532 : increasing (vertices532.toList.map (vertexKey code532)) = true :=
  Eq.refl true
private theorem edgesRaw532 : ((orderedEdges code532) == edges532) = true :=
  Eq.refl true
private theorem adjRaw532 :
    ((predecessorsFrom code532 vertices532 edges532).toList == adj532.toList) = true :=
  Eq.refl true

private theorem adjChecked532 :
    (letI := codeOrder code532; indexedPredecessors code532.graph) = adj532 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code532 vertices532 increasingRaw532,
    beq_iff_eq.mp edgesRaw532]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw532)

private theorem strict532 :
    4 * codeD code532 < (Fintype.card code532.Vertex - 6) * codeC code532 :=
  MostafaFinal.strict_of_compact code532 adj532 witness532 scaled532 2
    adjChecked532.symm bfsRaw532 scoresRaw532 marginRaw532

private theorem decoded532 : decodeKey 4 [21, 289, 290, 560, 819] = some code532 := by
  have hserial : serialCode code532 = [21, 289, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code532 (by decide) (by decide +kernel)

private def code533 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[6, 0, 2, 0, 3].get⟩
private def adj533 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 5, 8], [4, 11, 13], [3, 9], [2, 8], [4, 7], [6, 10], [9, 14], [5, 12], [11, 13], [5, 12], [2, 10]]
private def witness533 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 1), (3, 1), (8, 1), (9, 2), (4, 1), (5, 1), (10, 1), (11, 2), (10, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 1), (2, 1), (7, 1), (8, 2), (3, 1), (4, 1), (9, 1), (10, 2), (9, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (2, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 1), (1, 1), (6, 1), (7, 2), (2, 1), (3, 1), (8, 1), (9, 2), (8, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (2, 2), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (0, 1), (6, 1), (3, 2), (2, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (0, 1), (5, 1), (6, 2), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 2), (3, 2), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 2), (5, 4), (4, 2), (2, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (2, 1), (6, 2), (1, 1), (0, 1), (5, 2), (4, 2), (3, 1), (4, 2), (3, 1), (3, 2)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 2), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (1, 1), (7, 1), (4, 2), (3, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1)], #v[(11, 2), (10, 2), (4, 2), (9, 2), (3, 2), (2, 2), (8, 2), (5, 4), (4, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (1, 1), (7, 1), (4, 2), (3, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1)]]
private def scaled533 : Vector Nat 15 := #v[0, 52, 206, 96, 176, 134, 132, 16, 10, 160, 180, 24, 2, 24, 192]
private def vertices533 : Vector code533.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code533.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code533.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code533.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code533.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code533.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code533.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code533.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code533.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code533.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code533.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code533.extra 0))⟩]
private def edges533 : List (code533.Vertex × code533.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code533.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code533.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code533.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code533.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code533.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code533.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code533.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code533.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code533.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code533.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code533.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code533.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code533.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code533.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code533.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code533.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code533.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code533.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code533.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code533.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code533.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code533.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw533 : bfsCheck 15 (adjData adj533) (witnessData witness533) = true :=
  Eq.refl true
private theorem scoresRaw533 : scoresCheck 15 4 (witnessData witness533) scaled533.toList = true :=
  Eq.refl true
private theorem marginRaw533 : marginCheck 15 (adjData adj533) scaled533.toList = true :=
  Eq.refl true
private theorem increasingRaw533 : increasing (vertices533.toList.map (vertexKey code533)) = true :=
  Eq.refl true
private theorem edgesRaw533 : ((orderedEdges code533) == edges533) = true :=
  Eq.refl true
private theorem adjRaw533 :
    ((predecessorsFrom code533 vertices533 edges533).toList == adj533.toList) = true :=
  Eq.refl true

private theorem adjChecked533 :
    (letI := codeOrder code533; indexedPredecessors code533.graph) = adj533 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code533 vertices533 increasingRaw533,
    beq_iff_eq.mp edgesRaw533]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw533)

private theorem strict533 :
    4 * codeD code533 < (Fintype.card code533.Vertex - 6) * codeC code533 :=
  MostafaFinal.strict_of_compact code533 adj533 witness533 scaled533 4
    adjChecked533.symm bfsRaw533 scoresRaw533 marginRaw533

private theorem decoded533 : decodeKey 4 [22, 288, 290, 560, 819] = some code533 := by
  have hserial : serialCode code533 = [22, 288, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code533 (by decide) (by decide +kernel)

private def code534 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[6, 1, 1, 0, 3].get⟩
private def adj534 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 14], [1, 7], [5, 6, 8], [2, 4], [4, 11, 13], [3, 9], [2, 4], [7, 10], [9, 14], [6, 12], [11, 13], [6, 12], [2, 10]]
private def witness534 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (9, 2), (8, 1), (10, 2), (3, 1), (8, 1), (4, 1), (5, 1), (11, 2), (12, 4), (11, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (8, 2), (7, 1), (9, 2), (2, 1), (7, 1), (3, 1), (4, 1), (10, 2), (11, 4), (10, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (2, 2), (1, 1), (3, 2), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (5, 4), (4, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (7, 2), (6, 1), (8, 2), (1, 1), (6, 1), (2, 1), (3, 1), (9, 2), (10, 4), (9, 2), (4, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (0, 1), (1, 1), (1, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 2), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (1, 1), (2, 1), (0, 1), (7, 2), (2, 1), (6, 2), (5, 2), (1, 1), (2, 2), (1, 1), (4, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (6, 2), (5, 1), (7, 2), (0, 1), (5, 1), (1, 1), (2, 1), (8, 2), (9, 4), (8, 2), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (2, 2), (2, 1), (5, 1), (0, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (1, 1), (4, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (5, 2), (2, 1), (3, 1), (1, 1), (0, 1), (6, 2), (7, 4), (6, 2), (1, 1)], #v[(11, 2), (10, 2), (4, 2), (9, 2), (2, 1), (3, 1), (1, 1), (8, 2), (3, 1), (7, 2), (6, 2), (0, 1), (1, 1), (2, 2), (5, 2)], #v[(12, 4), (11, 4), (5, 4), (10, 4), (3, 2), (4, 2), (2, 2), (9, 4), (4, 2), (8, 4), (7, 4), (1, 1), (0, 1), (1, 1), (6, 4)], #v[(11, 2), (10, 2), (4, 2), (9, 2), (2, 1), (3, 1), (1, 1), (8, 2), (3, 1), (7, 2), (6, 2), (2, 2), (1, 1), (0, 1), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (6, 4), (5, 2), (0, 1)]]
private def scaled534 : Vector Nat 15 := #v[0, 52, 198, 96, 162, 80, 134, 132, 80, 160, 180, 24, 2, 24, 192]
private def vertices534 : Vector code534.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code534.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code534.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code534.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code534.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code534.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code534.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code534.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code534.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code534.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code534.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code534.extra 0))⟩]
private def edges534 : List (code534.Vertex × code534.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code534.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code534.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code534.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code534.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code534.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code534.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code534.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code534.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code534.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code534.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code534.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code534.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code534.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code534.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code534.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code534.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code534.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code534.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code534.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code534.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code534.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code534.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw534 : bfsCheck 15 (adjData adj534) (witnessData witness534) = true :=
  Eq.refl true
private theorem scoresRaw534 : scoresCheck 15 4 (witnessData witness534) scaled534.toList = true :=
  Eq.refl true
private theorem marginRaw534 : marginCheck 15 (adjData adj534) scaled534.toList = true :=
  Eq.refl true
private theorem increasingRaw534 : increasing (vertices534.toList.map (vertexKey code534)) = true :=
  Eq.refl true
private theorem edgesRaw534 : ((orderedEdges code534) == edges534) = true :=
  Eq.refl true
private theorem adjRaw534 :
    ((predecessorsFrom code534 vertices534 edges534).toList == adj534.toList) = true :=
  Eq.refl true

private theorem adjChecked534 :
    (letI := codeOrder code534; indexedPredecessors code534.graph) = adj534 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code534 vertices534 increasingRaw534,
    beq_iff_eq.mp edgesRaw534]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw534)

private theorem strict534 :
    4 * codeD code534 < (Fintype.card code534.Vertex - 6) * codeC code534 :=
  MostafaFinal.strict_of_compact code534 adj534 witness534 scaled534 4
    adjChecked534.symm bfsRaw534 scoresRaw534 marginRaw534

private theorem decoded534 : decodeKey 4 [22, 289, 289, 560, 819] = some code534 := by
  have hserial : serialCode code534 = [22, 289, 289, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code534 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [21, 289, 289, 560, 820],
  [21, 289, 289, 561, 819],
  [21, 289, 290, 560, 819],
  [22, 288, 290, 560, 819],
  [22, 289, 289, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code530, code531, code532, code533, code534] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded530, decoded531, decoded532, decoded533, decoded534]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict530
  · exact strict531
  · exact strict532
  · exact strict533
  · exact strict534

end ScoreK4From0530To0535
