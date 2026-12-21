/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0385To0390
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

namespace ScoreK4From0385To0390

private def code385 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 3, 3].get⟩
private def adj385 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [11, 12, 14], [2, 3], [1, 7], [6, 8], [2, 7], [2, 10], [9, 11], [4, 10], [4, 13], [12, 14], [4, 13]]
private def witness385 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (8, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (7, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (6, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (0, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (7, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (6, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (1, 1), (6, 1), (8, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (2, 2), (7, 2), (9, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (1, 1), (6, 1), (8, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled385 : Vector Nat 15 := #v[0, 32, 104, 38, 67, 50, 10, 22, 34, 96, 90, 80, 12, 1, 12]
private def vertices385 : Vector code385.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code385.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code385.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code385.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code385.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code385.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code385.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code385.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code385.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code385.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code385.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code385.extra 4))⟩]
private def edges385 : List (code385.Vertex × code385.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code385.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code385.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code385.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code385.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code385.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code385.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code385.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code385.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code385.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code385.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code385.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code385.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code385.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code385.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code385.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code385.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code385.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code385.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code385.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code385.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code385.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code385.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw385 : bfsCheck 15 (adjData adj385) (witnessData witness385) = true :=
  Eq.refl true
private theorem scoresRaw385 : scoresCheck 15 2 (witnessData witness385) scaled385.toList = true :=
  Eq.refl true
private theorem marginRaw385 : marginCheck 15 (adjData adj385) scaled385.toList = true :=
  Eq.refl true
private theorem increasingRaw385 : increasing (vertices385.toList.map (vertexKey code385)) = true :=
  Eq.refl true
private theorem edgesRaw385 : ((orderedEdges code385) == edges385) = true :=
  Eq.refl true
private theorem adjRaw385 :
    ((predecessorsFrom code385 vertices385 edges385).toList == adj385.toList) = true :=
  Eq.refl true

private theorem adjChecked385 :
    (letI := codeOrder code385; indexedPredecessors code385.graph) = adj385 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code385 vertices385 increasingRaw385,
    beq_iff_eq.mp edgesRaw385]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw385)

private theorem strict385 :
    4 * codeD code385 < (Fintype.card code385.Vertex - 6) * codeC code385 :=
  MostafaFinal.strict_of_compact code385 adj385 witness385 scaled385 2
    adjChecked385.symm bfsRaw385 scoresRaw385 marginRaw385

private theorem decoded385 : decodeKey 4 [16, 290, 291, 563, 819] = some code385 := by
  have hserial : serialCode code385 = [16, 290, 291, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code385 (by decide) (by decide +kernel)

private def code386 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 4, 0, 5].get⟩
private def adj386 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 10, 14], [2, 3], [1, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness386 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (5, 2), (8, 4), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled386 : Vector Nat 15 := #v[0, 82, 212, 88, 188, 108, 28, 36, 56, 78, 62, 26, 8, 26, 62]
private def vertices386 : Vector code386.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code386.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code386.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code386.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code386.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code386.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code386.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code386.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code386.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code386.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code386.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code386.extra 4))⟩]
private def edges386 : List (code386.Vertex × code386.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code386.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code386.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code386.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code386.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code386.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code386.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code386.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code386.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code386.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code386.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code386.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code386.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code386.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code386.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code386.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code386.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code386.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code386.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code386.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code386.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code386.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code386.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw386 : bfsCheck 15 (adjData adj386) (witnessData witness386) = true :=
  Eq.refl true
private theorem scoresRaw386 : scoresCheck 15 4 (witnessData witness386) scaled386.toList = true :=
  Eq.refl true
private theorem marginRaw386 : marginCheck 15 (adjData adj386) scaled386.toList = true :=
  Eq.refl true
private theorem increasingRaw386 : increasing (vertices386.toList.map (vertexKey code386)) = true :=
  Eq.refl true
private theorem edgesRaw386 : ((orderedEdges code386) == edges386) = true :=
  Eq.refl true
private theorem adjRaw386 :
    ((predecessorsFrom code386 vertices386 edges386).toList == adj386.toList) = true :=
  Eq.refl true

private theorem adjChecked386 :
    (letI := codeOrder code386; indexedPredecessors code386.graph) = adj386 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code386 vertices386 increasingRaw386,
    beq_iff_eq.mp edgesRaw386]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw386)

private theorem strict386 :
    4 * codeD code386 < (Fintype.card code386.Vertex - 6) * codeC code386 :=
  MostafaFinal.strict_of_compact code386 adj386 witness386 scaled386 4
    adjChecked386.symm bfsRaw386 scoresRaw386 marginRaw386

private theorem decoded386 : decodeKey 4 [16, 290, 292, 560, 821] = some code386 := by
  have hserial : serialCode code386 = [16, 290, 292, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code386 (by decide) (by decide +kernel)

private def code387 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 4, 1, 4].get⟩
private def adj387 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 9, 10], [1, 5], [10, 11, 14], [2, 3], [1, 7], [6, 8], [7, 9], [2, 8], [2, 4], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness387 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (5, 1), (8, 2), (7, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (5, 1), (8, 2), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled387 : Vector Nat 15 := #v[0, 41, 106, 44, 82, 54, 14, 18, 28, 39, 90, 22, 2, 2, 22]
private def vertices387 : Vector code387.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code387.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code387.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code387.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code387.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code387.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code387.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code387.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code387.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code387.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code387.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code387.extra 4))⟩]
private def edges387 : List (code387.Vertex × code387.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code387.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code387.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code387.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code387.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code387.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code387.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code387.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code387.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code387.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code387.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code387.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code387.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code387.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code387.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code387.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code387.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code387.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code387.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code387.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code387.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code387.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code387.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw387 : bfsCheck 15 (adjData adj387) (witnessData witness387) = true :=
  Eq.refl true
private theorem scoresRaw387 : scoresCheck 15 2 (witnessData witness387) scaled387.toList = true :=
  Eq.refl true
private theorem marginRaw387 : marginCheck 15 (adjData adj387) scaled387.toList = true :=
  Eq.refl true
private theorem increasingRaw387 : increasing (vertices387.toList.map (vertexKey code387)) = true :=
  Eq.refl true
private theorem edgesRaw387 : ((orderedEdges code387) == edges387) = true :=
  Eq.refl true
private theorem adjRaw387 :
    ((predecessorsFrom code387 vertices387 edges387).toList == adj387.toList) = true :=
  Eq.refl true

private theorem adjChecked387 :
    (letI := codeOrder code387; indexedPredecessors code387.graph) = adj387 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code387 vertices387 increasingRaw387,
    beq_iff_eq.mp edgesRaw387]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw387)

private theorem strict387 :
    4 * codeD code387 < (Fintype.card code387.Vertex - 6) * codeC code387 :=
  MostafaFinal.strict_of_compact code387 adj387 witness387 scaled387 2
    adjChecked387.symm bfsRaw387 scoresRaw387 marginRaw387

private theorem decoded387 : decodeKey 4 [16, 290, 292, 561, 820] = some code387 := by
  have hserial : serialCode code387 = [16, 290, 292, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code387 (by decide) (by decide +kernel)

private def code388 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 4, 2, 3].get⟩
private def adj388 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 9, 10], [1, 5], [11, 12, 14], [2, 3], [1, 7], [6, 8], [7, 9], [2, 8], [2, 11], [4, 10], [4, 13], [12, 14], [4, 13]]
private def witness388 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (7, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (6, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (5, 1), (8, 2), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 2), (6, 2), (9, 4), (8, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (5, 1), (8, 2), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled388 : Vector Nat 15 := #v[0, 82, 212, 88, 134, 108, 28, 36, 56, 78, 180, 160, 24, 2, 24]
private def vertices388 : Vector code388.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code388.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code388.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code388.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code388.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code388.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code388.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code388.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code388.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code388.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code388.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code388.extra 4))⟩]
private def edges388 : List (code388.Vertex × code388.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code388.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code388.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code388.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code388.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code388.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code388.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code388.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code388.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code388.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code388.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code388.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code388.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code388.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code388.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code388.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code388.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code388.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code388.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code388.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code388.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code388.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code388.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw388 : bfsCheck 15 (adjData adj388) (witnessData witness388) = true :=
  Eq.refl true
private theorem scoresRaw388 : scoresCheck 15 4 (witnessData witness388) scaled388.toList = true :=
  Eq.refl true
private theorem marginRaw388 : marginCheck 15 (adjData adj388) scaled388.toList = true :=
  Eq.refl true
private theorem increasingRaw388 : increasing (vertices388.toList.map (vertexKey code388)) = true :=
  Eq.refl true
private theorem edgesRaw388 : ((orderedEdges code388) == edges388) = true :=
  Eq.refl true
private theorem adjRaw388 :
    ((predecessorsFrom code388 vertices388 edges388).toList == adj388.toList) = true :=
  Eq.refl true

private theorem adjChecked388 :
    (letI := codeOrder code388; indexedPredecessors code388.graph) = adj388 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code388 vertices388 increasingRaw388,
    beq_iff_eq.mp edgesRaw388]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw388)

private theorem strict388 :
    4 * codeD code388 < (Fintype.card code388.Vertex - 6) * codeC code388 :=
  MostafaFinal.strict_of_compact code388 adj388 witness388 scaled388 4
    adjChecked388.symm bfsRaw388 scoresRaw388 marginRaw388

private theorem decoded388 : decodeKey 4 [16, 290, 292, 562, 819] = some code388 := by
  have hserial : serialCode code388 = [16, 290, 292, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code388 (by decide) (by decide +kernel)

private def code389 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 5, 0, 4].get⟩
private def adj389 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [4, 5, 10], [1, 5], [2, 11, 14], [2, 3], [1, 7], [6, 8], [7, 9], [8, 10], [2, 9], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness389 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled389 : Vector Nat 15 := #v[0, 24, 52, 24, 41, 28, 9, 8, 12, 16, 21, 11, 1, 1, 11]
private def vertices389 : Vector code389.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code389.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code389.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code389.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code389.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code389.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code389.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code389.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code389.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code389.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code389.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code389.extra 4))⟩]
private def edges389 : List (code389.Vertex × code389.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code389.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code389.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code389.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code389.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code389.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code389.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code389.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code389.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code389.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code389.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code389.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code389.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code389.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code389.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code389.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code389.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code389.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code389.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code389.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code389.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code389.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code389.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw389 : bfsCheck 15 (adjData adj389) (witnessData witness389) = true :=
  Eq.refl true
private theorem scoresRaw389 : scoresCheck 15 1 (witnessData witness389) scaled389.toList = true :=
  Eq.refl true
private theorem marginRaw389 : marginCheck 15 (adjData adj389) scaled389.toList = true :=
  Eq.refl true
private theorem increasingRaw389 : increasing (vertices389.toList.map (vertexKey code389)) = true :=
  Eq.refl true
private theorem edgesRaw389 : ((orderedEdges code389) == edges389) = true :=
  Eq.refl true
private theorem adjRaw389 :
    ((predecessorsFrom code389 vertices389 edges389).toList == adj389.toList) = true :=
  Eq.refl true

private theorem adjChecked389 :
    (letI := codeOrder code389; indexedPredecessors code389.graph) = adj389 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code389 vertices389 increasingRaw389,
    beq_iff_eq.mp edgesRaw389]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw389)

private theorem strict389 :
    4 * codeD code389 < (Fintype.card code389.Vertex - 6) * codeC code389 :=
  MostafaFinal.strict_of_compact code389 adj389 witness389 scaled389 1
    adjChecked389.symm bfsRaw389 scoresRaw389 marginRaw389

private theorem decoded389 : decodeKey 4 [16, 290, 293, 560, 820] = some code389 := by
  have hserial : serialCode code389 = [16, 290, 293, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code389 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 290, 291, 563, 819],
  [16, 290, 292, 560, 821],
  [16, 290, 292, 561, 820],
  [16, 290, 292, 562, 819],
  [16, 290, 293, 560, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code385, code386, code387, code388, code389] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded385, decoded386, decoded387, decoded388, decoded389]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict385
  · exact strict386
  · exact strict387
  · exact strict388
  · exact strict389

end ScoreK4From0385To0390
