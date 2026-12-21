/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0470To0475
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

namespace ScoreK4From0470To0475

private def code470 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 1, 6].get⟩
private def adj470 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [8, 9, 14], [2, 4], [4, 6], [6, 10], [9, 11], [10, 12], [11, 13], [12, 14], [6, 13]]
private def witness470 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (7, 2), (4, 1), (6, 2), (8, 2), (9, 2), (10, 2), (10, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled470 : Vector Nat 15 := #v[0, 26, 67, 48, 97, 36, 102, 36, 98, 38, 22, 6, 6, 22, 38]
private def vertices470 : Vector code470.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code470.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code470.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code470.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code470.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code470.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code470.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code470.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code470.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code470.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code470.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code470.extra 4))⟩]
private def edges470 : List (code470.Vertex × code470.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code470.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code470.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code470.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code470.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code470.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code470.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code470.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code470.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code470.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code470.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code470.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code470.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code470.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code470.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code470.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code470.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code470.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code470.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code470.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code470.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code470.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code470.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw470 : bfsCheck 15 (adjData adj470) (witnessData witness470) = true :=
  Eq.refl true
private theorem scoresRaw470 : scoresCheck 15 2 (witnessData witness470) scaled470.toList = true :=
  Eq.refl true
private theorem marginRaw470 : marginCheck 15 (adjData adj470) scaled470.toList = true :=
  Eq.refl true
private theorem increasingRaw470 : increasing (vertices470.toList.map (vertexKey code470)) = true :=
  Eq.refl true
private theorem edgesRaw470 : ((orderedEdges code470) == edges470) = true :=
  Eq.refl true
private theorem adjRaw470 :
    ((predecessorsFrom code470 vertices470 edges470).toList == adj470.toList) = true :=
  Eq.refl true

private theorem adjChecked470 :
    (letI := codeOrder code470; indexedPredecessors code470.graph) = adj470 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code470 vertices470 increasingRaw470,
    beq_iff_eq.mp edgesRaw470]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw470)

private theorem strict470 :
    4 * codeD code470 < (Fintype.card code470.Vertex - 6) * codeC code470 :=
  MostafaFinal.strict_of_compact code470 adj470 witness470 scaled470 2
    adjChecked470.symm bfsRaw470 scoresRaw470 marginRaw470

private theorem decoded470 : decodeKey 4 [18, 289, 289, 561, 822] = some code470 := by
  have hserial : serialCode code470 = [18, 289, 289, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code470 (by decide) (by decide +kernel)

private def code471 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 2, 5].get⟩
private def adj471 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [9, 10, 14], [2, 4], [4, 9], [6, 8], [6, 11], [10, 12], [11, 13], [12, 14], [6, 13]]
private def witness471 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (8, 2), (4, 1), (6, 2), (7, 2), (9, 2), (10, 2), (11, 4), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(11, 4), (10, 4), (8, 4), (9, 4), (6, 2), (7, 2), (3, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled471 : Vector Nat 15 := #v[0, 52, 134, 96, 194, 72, 188, 72, 196, 192, 62, 26, 8, 26, 62]
private def vertices471 : Vector code471.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code471.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code471.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code471.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code471.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code471.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code471.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code471.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code471.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code471.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code471.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code471.extra 4))⟩]
private def edges471 : List (code471.Vertex × code471.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code471.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code471.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code471.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code471.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code471.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code471.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code471.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code471.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code471.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code471.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code471.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code471.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code471.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code471.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code471.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code471.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code471.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code471.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code471.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code471.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code471.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code471.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw471 : bfsCheck 15 (adjData adj471) (witnessData witness471) = true :=
  Eq.refl true
private theorem scoresRaw471 : scoresCheck 15 4 (witnessData witness471) scaled471.toList = true :=
  Eq.refl true
private theorem marginRaw471 : marginCheck 15 (adjData adj471) scaled471.toList = true :=
  Eq.refl true
private theorem increasingRaw471 : increasing (vertices471.toList.map (vertexKey code471)) = true :=
  Eq.refl true
private theorem edgesRaw471 : ((orderedEdges code471) == edges471) = true :=
  Eq.refl true
private theorem adjRaw471 :
    ((predecessorsFrom code471 vertices471 edges471).toList == adj471.toList) = true :=
  Eq.refl true

private theorem adjChecked471 :
    (letI := codeOrder code471; indexedPredecessors code471.graph) = adj471 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code471 vertices471 increasingRaw471,
    beq_iff_eq.mp edgesRaw471]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw471)

private theorem strict471 :
    4 * codeD code471 < (Fintype.card code471.Vertex - 6) * codeC code471 :=
  MostafaFinal.strict_of_compact code471 adj471 witness471 scaled471 4
    adjChecked471.symm bfsRaw471 scoresRaw471 marginRaw471

private theorem decoded471 : decodeKey 4 [18, 289, 289, 562, 821] = some code471 := by
  have hserial : serialCode code471 = [18, 289, 289, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code471 (by decide) (by decide +kernel)

private def code472 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 3, 4].get⟩
private def adj472 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [10, 11, 14], [2, 4], [4, 9], [8, 10], [6, 9], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness472 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (9, 2), (4, 1), (6, 2), (7, 2), (8, 2), (10, 2), (11, 2), (11, 2), (10, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (8, 2), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(11, 2), (10, 2), (8, 2), (9, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(11, 2), (10, 2), (8, 2), (9, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled472 : Vector Nat 15 := #v[0, 26, 67, 48, 97, 36, 82, 36, 98, 96, 90, 22, 2, 2, 22]
private def vertices472 : Vector code472.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code472.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code472.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code472.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code472.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code472.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code472.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code472.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code472.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code472.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code472.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code472.extra 4))⟩]
private def edges472 : List (code472.Vertex × code472.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code472.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code472.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code472.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code472.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code472.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code472.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code472.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code472.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code472.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code472.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code472.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code472.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code472.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code472.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code472.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code472.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code472.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code472.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code472.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code472.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code472.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code472.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw472 : bfsCheck 15 (adjData adj472) (witnessData witness472) = true :=
  Eq.refl true
private theorem scoresRaw472 : scoresCheck 15 2 (witnessData witness472) scaled472.toList = true :=
  Eq.refl true
private theorem marginRaw472 : marginCheck 15 (adjData adj472) scaled472.toList = true :=
  Eq.refl true
private theorem increasingRaw472 : increasing (vertices472.toList.map (vertexKey code472)) = true :=
  Eq.refl true
private theorem edgesRaw472 : ((orderedEdges code472) == edges472) = true :=
  Eq.refl true
private theorem adjRaw472 :
    ((predecessorsFrom code472 vertices472 edges472).toList == adj472.toList) = true :=
  Eq.refl true

private theorem adjChecked472 :
    (letI := codeOrder code472; indexedPredecessors code472.graph) = adj472 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code472 vertices472 increasingRaw472,
    beq_iff_eq.mp edgesRaw472]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw472)

private theorem strict472 :
    4 * codeD code472 < (Fintype.card code472.Vertex - 6) * codeC code472 :=
  MostafaFinal.strict_of_compact code472 adj472 witness472 scaled472 2
    adjChecked472.symm bfsRaw472 scoresRaw472 marginRaw472

private theorem decoded472 : decodeKey 4 [18, 289, 289, 563, 820] = some code472 := by
  have hserial : serialCode code472 = [18, 289, 289, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code472 (by decide) (by decide +kernel)

private def code473 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 4, 3].get⟩
private def adj473 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [11, 12, 14], [2, 4], [4, 9], [8, 10], [9, 11], [6, 10], [6, 13], [12, 14], [6, 13]]
private def witness473 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (10, 2), (4, 1), (6, 2), (7, 2), (8, 2), (9, 2), (11, 2), (12, 4), (11, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (9, 2), (3, 1), (5, 2), (6, 2), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (7, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (8, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (6, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(11, 2), (10, 2), (8, 2), (9, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(12, 4), (11, 4), (9, 4), (10, 4), (7, 2), (8, 2), (2, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(11, 2), (10, 2), (8, 2), (9, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled473 : Vector Nat 15 := #v[0, 52, 134, 96, 194, 72, 134, 72, 196, 192, 180, 160, 24, 2, 24]
private def vertices473 : Vector code473.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code473.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code473.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code473.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code473.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code473.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code473.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code473.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code473.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code473.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code473.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code473.extra 4))⟩]
private def edges473 : List (code473.Vertex × code473.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code473.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code473.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code473.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code473.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code473.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code473.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code473.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code473.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code473.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code473.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code473.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code473.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code473.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code473.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code473.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code473.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code473.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code473.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code473.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code473.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code473.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code473.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw473 : bfsCheck 15 (adjData adj473) (witnessData witness473) = true :=
  Eq.refl true
private theorem scoresRaw473 : scoresCheck 15 4 (witnessData witness473) scaled473.toList = true :=
  Eq.refl true
private theorem marginRaw473 : marginCheck 15 (adjData adj473) scaled473.toList = true :=
  Eq.refl true
private theorem increasingRaw473 : increasing (vertices473.toList.map (vertexKey code473)) = true :=
  Eq.refl true
private theorem edgesRaw473 : ((orderedEdges code473) == edges473) = true :=
  Eq.refl true
private theorem adjRaw473 :
    ((predecessorsFrom code473 vertices473 edges473).toList == adj473.toList) = true :=
  Eq.refl true

private theorem adjChecked473 :
    (letI := codeOrder code473; indexedPredecessors code473.graph) = adj473 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code473 vertices473 increasingRaw473,
    beq_iff_eq.mp edgesRaw473]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw473)

private theorem strict473 :
    4 * codeD code473 < (Fintype.card code473.Vertex - 6) * codeC code473 :=
  MostafaFinal.strict_of_compact code473 adj473 witness473 scaled473 4
    adjChecked473.symm bfsRaw473 scoresRaw473 marginRaw473

private theorem decoded473 : decodeKey 4 [18, 289, 289, 564, 819] = some code473 := by
  have hserial : serialCode code473 = [18, 289, 289, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code473 (by decide) (by decide +kernel)

private def code474 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 0, 6].get⟩
private def adj474 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 9, 14], [2, 8], [4, 7], [6, 10], [9, 11], [10, 12], [11, 13], [12, 14], [6, 13]]
private def witness474 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled474 : Vector Nat 15 := #v[0, 13, 34, 24, 50, 32, 51, 4, 8, 19, 11, 3, 3, 11, 19]
private def vertices474 : Vector code474.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code474.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code474.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code474.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code474.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code474.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code474.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code474.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code474.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code474.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code474.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code474.extra 4))⟩]
private def edges474 : List (code474.Vertex × code474.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code474.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code474.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code474.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code474.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code474.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code474.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code474.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code474.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code474.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code474.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code474.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code474.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code474.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code474.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code474.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code474.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code474.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code474.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code474.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code474.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code474.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code474.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw474 : bfsCheck 15 (adjData adj474) (witnessData witness474) = true :=
  Eq.refl true
private theorem scoresRaw474 : scoresCheck 15 1 (witnessData witness474) scaled474.toList = true :=
  Eq.refl true
private theorem marginRaw474 : marginCheck 15 (adjData adj474) scaled474.toList = true :=
  Eq.refl true
private theorem increasingRaw474 : increasing (vertices474.toList.map (vertexKey code474)) = true :=
  Eq.refl true
private theorem edgesRaw474 : ((orderedEdges code474) == edges474) = true :=
  Eq.refl true
private theorem adjRaw474 :
    ((predecessorsFrom code474 vertices474 edges474).toList == adj474.toList) = true :=
  Eq.refl true

private theorem adjChecked474 :
    (letI := codeOrder code474; indexedPredecessors code474.graph) = adj474 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code474 vertices474 increasingRaw474,
    beq_iff_eq.mp edgesRaw474]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw474)

private theorem strict474 :
    4 * codeD code474 < (Fintype.card code474.Vertex - 6) * codeC code474 :=
  MostafaFinal.strict_of_compact code474 adj474 witness474 scaled474 1
    adjChecked474.symm bfsRaw474 scoresRaw474 marginRaw474

private theorem decoded474 : decodeKey 4 [18, 289, 290, 560, 822] = some code474 := by
  have hserial : serialCode code474 = [18, 289, 290, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code474 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 289, 289, 561, 822],
  [18, 289, 289, 562, 821],
  [18, 289, 289, 563, 820],
  [18, 289, 289, 564, 819],
  [18, 289, 290, 560, 822]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code470, code471, code472, code473, code474] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded470, decoded471, decoded472, decoded473, decoded474]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict470
  · exact strict471
  · exact strict472
  · exact strict473
  · exact strict474

end ScoreK4From0470To0475
