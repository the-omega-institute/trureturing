/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0580To0585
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

namespace ScoreK4From0580To0585

private def code580 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 1, 3, 5].get⟩
private def adj580 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 9, 13], [1, 4], [2, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness580 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (7, 2), (6, 2), (3, 2), (4, 2), (8, 2), (9, 4), (8, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled580 : Vector Nat 14 := #v[0, 188, 122, 144, 168, 168, 22, 2, 22, 56, 24, 8, 24, 56]
private def vertices580 : Vector code580.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code580.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code580.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code580.extra 4))⟩]
private def edges580 : List (code580.Vertex × code580.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code580.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code580.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code580.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code580.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code580.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code580.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code580.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code580.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code580.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code580.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code580.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code580.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw580 : bfsCheck 14 (adjData adj580) (witnessData witness580) = true :=
  Eq.refl true
private theorem scoresRaw580 : scoresCheck 14 4 (witnessData witness580) scaled580.toList = true :=
  Eq.refl true
private theorem marginRaw580 : marginCheck 14 (adjData adj580) scaled580.toList = true :=
  Eq.refl true
private theorem increasingRaw580 : increasing (vertices580.toList.map (vertexKey code580)) = true :=
  Eq.refl true
private theorem edgesRaw580 : ((orderedEdges code580) == edges580) = true :=
  Eq.refl true
private theorem adjRaw580 :
    ((predecessorsFrom code580 vertices580 edges580).toList == adj580.toList) = true :=
  Eq.refl true

private theorem adjChecked580 :
    (letI := codeOrder code580; indexedPredecessors code580.graph) = adj580 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code580 vertices580 increasingRaw580,
    beq_iff_eq.mp edgesRaw580]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw580)

private theorem strict580 :
    4 * codeD code580 < (Fintype.card code580.Vertex - 6) * codeC code580 :=
  MostafaFinal.strict_of_compact code580 adj580 witness580 scaled580 4
    adjChecked580.symm bfsRaw580 scoresRaw580 marginRaw580

private theorem decoded580 : decodeKey 4 [16, 289, 305, 547, 821] = some code580 := by
  have hserial : serialCode code580 = [16, 289, 305, 547, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code580 (by decide) (by decide +kernel)

private def code581 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 1, 4, 4].get⟩
private def adj581 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 9], [1, 2], [5, 10, 13], [1, 4], [2, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness581 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled581 : Vector Nat 14 := #v[0, 48, 37, 40, 37, 40, 10, 1, 1, 10, 10, 1, 1, 10]
private def vertices581 : Vector code581.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code581.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code581.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code581.extra 4))⟩]
private def edges581 : List (code581.Vertex × code581.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code581.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code581.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code581.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code581.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code581.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code581.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code581.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code581.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code581.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code581.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code581.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code581.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw581 : bfsCheck 14 (adjData adj581) (witnessData witness581) = true :=
  Eq.refl true
private theorem scoresRaw581 : scoresCheck 14 1 (witnessData witness581) scaled581.toList = true :=
  Eq.refl true
private theorem marginRaw581 : marginCheck 14 (adjData adj581) scaled581.toList = true :=
  Eq.refl true
private theorem increasingRaw581 : increasing (vertices581.toList.map (vertexKey code581)) = true :=
  Eq.refl true
private theorem edgesRaw581 : ((orderedEdges code581) == edges581) = true :=
  Eq.refl true
private theorem adjRaw581 :
    ((predecessorsFrom code581 vertices581 edges581).toList == adj581.toList) = true :=
  Eq.refl true

private theorem adjChecked581 :
    (letI := codeOrder code581; indexedPredecessors code581.graph) = adj581 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code581 vertices581 increasingRaw581,
    beq_iff_eq.mp edgesRaw581]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw581)

private theorem strict581 :
    4 * codeD code581 < (Fintype.card code581.Vertex - 6) * codeC code581 :=
  MostafaFinal.strict_of_compact code581 adj581 witness581 scaled581 1
    adjChecked581.symm bfsRaw581 scoresRaw581 marginRaw581

private theorem decoded581 : decodeKey 4 [16, 289, 305, 548, 820] = some code581 := by
  have hserial : serialCode code581 = [16, 289, 305, 548, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code581 (by decide) (by decide +kernel)

private def code582 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 2, 3, 4].get⟩
private def adj582 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 10, 13], [1, 6], [4, 5], [2, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness582 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (7, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (2, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (2, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled582 : Vector Nat 14 := #v[0, 94, 61, 72, 74, 84, 80, 11, 1, 11, 20, 2, 2, 20]
private def vertices582 : Vector code582.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code582.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code582.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code582.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code582.extra 4))⟩]
private def edges582 : List (code582.Vertex × code582.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code582.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code582.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code582.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code582.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code582.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code582.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code582.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code582.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code582.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code582.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code582.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code582.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code582.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw582 : bfsCheck 14 (adjData adj582) (witnessData witness582) = true :=
  Eq.refl true
private theorem scoresRaw582 : scoresCheck 14 2 (witnessData witness582) scaled582.toList = true :=
  Eq.refl true
private theorem marginRaw582 : marginCheck 14 (adjData adj582) scaled582.toList = true :=
  Eq.refl true
private theorem increasingRaw582 : increasing (vertices582.toList.map (vertexKey code582)) = true :=
  Eq.refl true
private theorem edgesRaw582 : ((orderedEdges code582) == edges582) = true :=
  Eq.refl true
private theorem adjRaw582 :
    ((predecessorsFrom code582 vertices582 edges582).toList == adj582.toList) = true :=
  Eq.refl true

private theorem adjChecked582 :
    (letI := codeOrder code582; indexedPredecessors code582.graph) = adj582 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code582 vertices582 increasingRaw582,
    beq_iff_eq.mp edgesRaw582]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw582)

private theorem strict582 :
    4 * codeD code582 < (Fintype.card code582.Vertex - 6) * codeC code582 :=
  MostafaFinal.strict_of_compact code582 adj582 witness582 scaled582 2
    adjChecked582.symm bfsRaw582 scoresRaw582 marginRaw582

private theorem decoded582 : decodeKey 4 [16, 289, 306, 547, 820] = some code582 := by
  have hserial : serialCode code582 = [16, 289, 306, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code582 (by decide) (by decide +kernel)

private def code583 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 2, 4, 3].get⟩
private def adj583 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 10], [1, 2], [6, 11, 13], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [2, 9], [4, 12], [11, 13], [4, 12]]
private def witness583 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (7, 1), (5, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (7, 1), (5, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (7, 2), (6, 2), (2, 2), (4, 2), (3, 2), (8, 2), (9, 2), (9, 2), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled583 : Vector Nat 14 := #v[0, 96, 74, 80, 61, 80, 72, 20, 2, 2, 20, 11, 1, 11]
private def vertices583 : Vector code583.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code583.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code583.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code583.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code583.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code583.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code583.extra 4))⟩]
private def edges583 : List (code583.Vertex × code583.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code583.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code583.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code583.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code583.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code583.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code583.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code583.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code583.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code583.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code583.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code583.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code583.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code583.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code583.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code583.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code583.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw583 : bfsCheck 14 (adjData adj583) (witnessData witness583) = true :=
  Eq.refl true
private theorem scoresRaw583 : scoresCheck 14 2 (witnessData witness583) scaled583.toList = true :=
  Eq.refl true
private theorem marginRaw583 : marginCheck 14 (adjData adj583) scaled583.toList = true :=
  Eq.refl true
private theorem increasingRaw583 : increasing (vertices583.toList.map (vertexKey code583)) = true :=
  Eq.refl true
private theorem edgesRaw583 : ((orderedEdges code583) == edges583) = true :=
  Eq.refl true
private theorem adjRaw583 :
    ((predecessorsFrom code583 vertices583 edges583).toList == adj583.toList) = true :=
  Eq.refl true

private theorem adjChecked583 :
    (letI := codeOrder code583; indexedPredecessors code583.graph) = adj583 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code583 vertices583 increasingRaw583,
    beq_iff_eq.mp edgesRaw583]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw583)

private theorem strict583 :
    4 * codeD code583 < (Fintype.card code583.Vertex - 6) * codeC code583 :=
  MostafaFinal.strict_of_compact code583 adj583 witness583 scaled583 2
    adjChecked583.symm bfsRaw583 scoresRaw583 marginRaw583

private theorem decoded583 : decodeKey 4 [16, 289, 306, 548, 819] = some code583 := by
  have hserial : serialCode code583 = [16, 289, 306, 548, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code583 (by decide) (by decide +kernel)

private def code584 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 3, 3, 3].get⟩
private def adj584 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 8, 10], [1, 2], [7, 11, 13], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [2, 9], [4, 12], [11, 13], [4, 12]]
private def witness584 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 2), (8, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (8, 2), (5, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 4), (9, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (8, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (9, 2), (10, 4), (9, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled584 : Vector Nat 14 := #v[0, 188, 122, 144, 122, 168, 160, 144, 22, 2, 22, 22, 2, 22]
private def vertices584 : Vector code584.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code584.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code584.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code584.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code584.extra 4))⟩]
private def edges584 : List (code584.Vertex × code584.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code584.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code584.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code584.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code584.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code584.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code584.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code584.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code584.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code584.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code584.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code584.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code584.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code584.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code584.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw584 : bfsCheck 14 (adjData adj584) (witnessData witness584) = true :=
  Eq.refl true
private theorem scoresRaw584 : scoresCheck 14 4 (witnessData witness584) scaled584.toList = true :=
  Eq.refl true
private theorem marginRaw584 : marginCheck 14 (adjData adj584) scaled584.toList = true :=
  Eq.refl true
private theorem increasingRaw584 : increasing (vertices584.toList.map (vertexKey code584)) = true :=
  Eq.refl true
private theorem edgesRaw584 : ((orderedEdges code584) == edges584) = true :=
  Eq.refl true
private theorem adjRaw584 :
    ((predecessorsFrom code584 vertices584 edges584).toList == adj584.toList) = true :=
  Eq.refl true

private theorem adjChecked584 :
    (letI := codeOrder code584; indexedPredecessors code584.graph) = adj584 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code584 vertices584 increasingRaw584,
    beq_iff_eq.mp edgesRaw584]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw584)

private theorem strict584 :
    4 * codeD code584 < (Fintype.card code584.Vertex - 6) * codeC code584 :=
  MostafaFinal.strict_of_compact code584 adj584 witness584 scaled584 4
    adjChecked584.symm bfsRaw584 scoresRaw584 marginRaw584

private theorem decoded584 : decodeKey 4 [16, 289, 307, 547, 819] = some code584 := by
  have hserial : serialCode code584 = [16, 289, 307, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code584 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 305, 547, 821],
  [16, 289, 305, 548, 820],
  [16, 289, 306, 547, 820],
  [16, 289, 306, 548, 819],
  [16, 289, 307, 547, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code580, code581, code582, code583, code584] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded580, decoded581, decoded582, decoded583, decoded584]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict580
  · exact strict581
  · exact strict582
  · exact strict583
  · exact strict584

end ScoreK4From0580To0585
