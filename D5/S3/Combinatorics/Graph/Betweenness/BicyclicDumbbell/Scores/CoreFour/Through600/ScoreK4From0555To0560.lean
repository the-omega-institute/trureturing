/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0555To0560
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

namespace ScoreK4From0555To0560

private def code555 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 3, 3, 3].get⟩
private def adj555 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 10, 12], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [2, 8], [3, 11], [10, 12], [3, 11]]
private def witness555 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(4, 2), (3, 2), (2, 2), (7, 2), (4, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled555 : Vector Nat 13 := #v[0, 156, 110, 110, 144, 140, 128, 20, 2, 20, 20, 2, 20]
private def vertices555 : Vector code555.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code555.extra 4))⟩]
private def edges555 : List (code555.Vertex × code555.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code555.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code555.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code555.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code555.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code555.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code555.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code555.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code555.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code555.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw555 : bfsCheck 13 (adjData adj555) (witnessData witness555) = true :=
  Eq.refl true
private theorem scoresRaw555 : scoresCheck 13 4 (witnessData witness555) scaled555.toList = true :=
  Eq.refl true
private theorem marginRaw555 : marginCheck 13 (adjData adj555) scaled555.toList = true :=
  Eq.refl true
private theorem increasingRaw555 : increasing (vertices555.toList.map (vertexKey code555)) = true :=
  Eq.refl true
private theorem edgesRaw555 : ((orderedEdges code555) == edges555) = true :=
  Eq.refl true
private theorem adjRaw555 :
    ((predecessorsFrom code555 vertices555 edges555).toList == adj555.toList) = true :=
  Eq.refl true

private theorem adjChecked555 :
    (letI := codeOrder code555; indexedPredecessors code555.graph) = adj555 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code555 vertices555 increasingRaw555,
    beq_iff_eq.mp edgesRaw555]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw555)

private theorem strict555 :
    4 * codeD code555 < (Fintype.card code555.Vertex - 6) * codeC code555 :=
  MostafaFinal.strict_of_compact code555 adj555 witness555 scaled555 4
    adjChecked555.symm bfsRaw555 scoresRaw555 marginRaw555

private theorem decoded555 : decodeKey 4 [16, 288, 307, 547, 819] = some code555 := by
  have hserial : serialCode code555 = [16, 288, 307, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code555 (by decide) (by decide +kernel)

private def code556 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 1, 3, 4].get⟩
private def adj556 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 9, 12], [1, 4], [2, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness556 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled556 : Vector Nat 13 := #v[0, 82, 55, 64, 66, 70, 10, 1, 10, 18, 2, 2, 18]
private def vertices556 : Vector code556.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code556.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code556.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code556.extra 4))⟩]
private def edges556 : List (code556.Vertex × code556.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code556.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code556.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code556.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code556.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code556.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code556.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code556.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw556 : bfsCheck 13 (adjData adj556) (witnessData witness556) = true :=
  Eq.refl true
private theorem scoresRaw556 : scoresCheck 13 2 (witnessData witness556) scaled556.toList = true :=
  Eq.refl true
private theorem marginRaw556 : marginCheck 13 (adjData adj556) scaled556.toList = true :=
  Eq.refl true
private theorem increasingRaw556 : increasing (vertices556.toList.map (vertexKey code556)) = true :=
  Eq.refl true
private theorem edgesRaw556 : ((orderedEdges code556) == edges556) = true :=
  Eq.refl true
private theorem adjRaw556 :
    ((predecessorsFrom code556 vertices556 edges556).toList == adj556.toList) = true :=
  Eq.refl true

private theorem adjChecked556 :
    (letI := codeOrder code556; indexedPredecessors code556.graph) = adj556 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code556 vertices556 increasingRaw556,
    beq_iff_eq.mp edgesRaw556]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw556)

private theorem strict556 :
    4 * codeD code556 < (Fintype.card code556.Vertex - 6) * codeC code556 :=
  MostafaFinal.strict_of_compact code556 adj556 witness556 scaled556 2
    adjChecked556.symm bfsRaw556 scoresRaw556 marginRaw556

private theorem decoded556 : decodeKey 4 [16, 289, 305, 547, 820] = some code556 := by
  have hserial : serialCode code556 = [16, 289, 305, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code556 (by decide) (by decide +kernel)

private def code557 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 2, 3, 3].get⟩
private def adj557 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 10, 12], [1, 6], [4, 5], [2, 8], [7, 9], [2, 8], [4, 11], [10, 12], [4, 11]]
private def witness557 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (7, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (7, 2), (6, 2), (2, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled557 : Vector Nat 13 := #v[0, 164, 110, 128, 110, 140, 128, 20, 2, 20, 20, 2, 20]
private def vertices557 : Vector code557.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code557.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code557.extra 4))⟩]
private def edges557 : List (code557.Vertex × code557.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code557.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code557.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code557.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code557.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code557.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code557.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code557.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code557.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code557.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code557.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw557 : bfsCheck 13 (adjData adj557) (witnessData witness557) = true :=
  Eq.refl true
private theorem scoresRaw557 : scoresCheck 13 4 (witnessData witness557) scaled557.toList = true :=
  Eq.refl true
private theorem marginRaw557 : marginCheck 13 (adjData adj557) scaled557.toList = true :=
  Eq.refl true
private theorem increasingRaw557 : increasing (vertices557.toList.map (vertexKey code557)) = true :=
  Eq.refl true
private theorem edgesRaw557 : ((orderedEdges code557) == edges557) = true :=
  Eq.refl true
private theorem adjRaw557 :
    ((predecessorsFrom code557 vertices557 edges557).toList == adj557.toList) = true :=
  Eq.refl true

private theorem adjChecked557 :
    (letI := codeOrder code557; indexedPredecessors code557.graph) = adj557 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code557 vertices557 increasingRaw557,
    beq_iff_eq.mp edgesRaw557]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw557)

private theorem strict557 :
    4 * codeD code557 < (Fintype.card code557.Vertex - 6) * codeC code557 :=
  MostafaFinal.strict_of_compact code557 adj557 witness557 scaled557 4
    adjChecked557.symm bfsRaw557 scoresRaw557 marginRaw557

private theorem decoded557 : decodeKey 4 [16, 289, 306, 547, 819] = some code557 := by
  have hserial : serialCode code557 = [16, 289, 306, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code557 (by decide) (by decide +kernel)

private def code558 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 3, 5].get⟩
private def adj558 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 8, 12], [3, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness558 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 4), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled558 : Vector Nat 13 := #v[0, 44, 176, 110, 148, 20, 2, 20, 50, 22, 8, 22, 50]
private def vertices558 : Vector code558.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code558.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code558.extra 4))⟩]
private def edges558 : List (code558.Vertex × code558.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code558.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code558.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code558.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code558.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code558.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw558 : bfsCheck 13 (adjData adj558) (witnessData witness558) = true :=
  Eq.refl true
private theorem scoresRaw558 : scoresCheck 13 4 (witnessData witness558) scaled558.toList = true :=
  Eq.refl true
private theorem marginRaw558 : marginCheck 13 (adjData adj558) scaled558.toList = true :=
  Eq.refl true
private theorem increasingRaw558 : increasing (vertices558.toList.map (vertexKey code558)) = true :=
  Eq.refl true
private theorem edgesRaw558 : ((orderedEdges code558) == edges558) = true :=
  Eq.refl true
private theorem adjRaw558 :
    ((predecessorsFrom code558 vertices558 edges558).toList == adj558.toList) = true :=
  Eq.refl true

private theorem adjChecked558 :
    (letI := codeOrder code558; indexedPredecessors code558.graph) = adj558 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code558 vertices558 increasingRaw558,
    beq_iff_eq.mp edgesRaw558]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw558)

private theorem strict558 :
    4 * codeD code558 < (Fintype.card code558.Vertex - 6) * codeC code558 :=
  MostafaFinal.strict_of_compact code558 adj558 witness558 scaled558 4
    adjChecked558.symm bfsRaw558 scoresRaw558 marginRaw558

private theorem decoded558 : decodeKey 4 [17, 288, 304, 547, 821] = some code558 := by
  have hserial : serialCode code558 = [17, 288, 304, 547, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code558 (by decide) (by decide +kernel)

private def code559 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 4, 4].get⟩
private def adj559 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 9, 12], [3, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness559 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled559 : Vector Nat 13 := #v[0, 11, 45, 33, 33, 9, 1, 1, 9, 9, 1, 1, 9]
private def vertices559 : Vector code559.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code559.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code559.extra 4))⟩]
private def edges559 : List (code559.Vertex × code559.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code559.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code559.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw559 : bfsCheck 13 (adjData adj559) (witnessData witness559) = true :=
  Eq.refl true
private theorem scoresRaw559 : scoresCheck 13 1 (witnessData witness559) scaled559.toList = true :=
  Eq.refl true
private theorem marginRaw559 : marginCheck 13 (adjData adj559) scaled559.toList = true :=
  Eq.refl true
private theorem increasingRaw559 : increasing (vertices559.toList.map (vertexKey code559)) = true :=
  Eq.refl true
private theorem edgesRaw559 : ((orderedEdges code559) == edges559) = true :=
  Eq.refl true
private theorem adjRaw559 :
    ((predecessorsFrom code559 vertices559 edges559).toList == adj559.toList) = true :=
  Eq.refl true

private theorem adjChecked559 :
    (letI := codeOrder code559; indexedPredecessors code559.graph) = adj559 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code559 vertices559 increasingRaw559,
    beq_iff_eq.mp edgesRaw559]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw559)

private theorem strict559 :
    4 * codeD code559 < (Fintype.card code559.Vertex - 6) * codeC code559 :=
  MostafaFinal.strict_of_compact code559 adj559 witness559 scaled559 1
    adjChecked559.symm bfsRaw559 scoresRaw559 marginRaw559

private theorem decoded559 : decodeKey 4 [17, 288, 304, 548, 820] = some code559 := by
  have hserial : serialCode code559 = [17, 288, 304, 548, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code559 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 307, 547, 819],
  [16, 289, 305, 547, 820],
  [16, 289, 306, 547, 819],
  [17, 288, 304, 547, 821],
  [17, 288, 304, 548, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code555, code556, code557, code558, code559] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded555, decoded556, decoded557, decoded558, decoded559]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict555
  · exact strict556
  · exact strict557
  · exact strict558
  · exact strict559

end ScoreK4From0555To0560
