/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0415To0420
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

namespace ScoreK4From0415To0420

private def code415 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 5, 1, 4].get⟩
private def adj415 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 10], [9, 11, 14], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [3, 8], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness415 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled415 : Vector Nat 15 := #v[0, 13, 39, 55, 41, 13, 5, 3, 9, 45, 17, 11, 1, 1, 11]
private def vertices415 : Vector code415.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code415.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code415.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code415.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code415.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code415.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code415.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code415.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code415.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code415.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code415.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code415.extra 4))⟩]
private def edges415 : List (code415.Vertex × code415.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code415.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code415.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code415.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code415.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code415.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code415.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code415.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code415.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code415.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code415.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code415.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code415.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code415.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code415.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code415.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code415.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code415.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code415.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code415.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code415.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code415.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code415.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw415 : bfsCheck 15 (adjData adj415) (witnessData witness415) = true :=
  Eq.refl true
private theorem scoresRaw415 : scoresCheck 15 1 (witnessData witness415) scaled415.toList = true :=
  Eq.refl true
private theorem marginRaw415 : marginCheck 15 (adjData adj415) scaled415.toList = true :=
  Eq.refl true
private theorem increasingRaw415 : increasing (vertices415.toList.map (vertexKey code415)) = true :=
  Eq.refl true
private theorem edgesRaw415 : ((orderedEdges code415) == edges415) = true :=
  Eq.refl true
private theorem adjRaw415 :
    ((predecessorsFrom code415 vertices415 edges415).toList == adj415.toList) = true :=
  Eq.refl true

private theorem adjChecked415 :
    (letI := codeOrder code415; indexedPredecessors code415.graph) = adj415 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code415 vertices415 increasingRaw415,
    beq_iff_eq.mp edgesRaw415]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw415)

private theorem strict415 :
    4 * codeD code415 < (Fintype.card code415.Vertex - 6) * codeC code415 :=
  MostafaFinal.strict_of_compact code415 adj415 witness415 scaled415 1
    adjChecked415.symm bfsRaw415 scoresRaw415 marginRaw415

private theorem decoded415 : decodeKey 4 [17, 288, 293, 561, 820] = some code415 := by
  have hserial : serialCode code415 = [17, 288, 293, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code415 (by decide) (by decide +kernel)

private def code416 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 5, 2, 3].get⟩
private def adj416 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [10, 12, 14], [2, 6], [5, 7], [6, 8], [7, 11], [3, 10], [4, 9], [3, 8], [4, 13], [12, 14], [4, 13]]
private def witness416 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (8, 2), (8, 2), (7, 2), (4, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled416 : Vector Nat 15 := #v[0, 26, 78, 110, 67, 26, 10, 6, 18, 90, 80, 34, 12, 1, 12]
private def vertices416 : Vector code416.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code416.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code416.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code416.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code416.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code416.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code416.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code416.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code416.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code416.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code416.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code416.extra 4))⟩]
private def edges416 : List (code416.Vertex × code416.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code416.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code416.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code416.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code416.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code416.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code416.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code416.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code416.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code416.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code416.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code416.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code416.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code416.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code416.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code416.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code416.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code416.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code416.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code416.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code416.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code416.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code416.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw416 : bfsCheck 15 (adjData adj416) (witnessData witness416) = true :=
  Eq.refl true
private theorem scoresRaw416 : scoresCheck 15 2 (witnessData witness416) scaled416.toList = true :=
  Eq.refl true
private theorem marginRaw416 : marginCheck 15 (adjData adj416) scaled416.toList = true :=
  Eq.refl true
private theorem increasingRaw416 : increasing (vertices416.toList.map (vertexKey code416)) = true :=
  Eq.refl true
private theorem edgesRaw416 : ((orderedEdges code416) == edges416) = true :=
  Eq.refl true
private theorem adjRaw416 :
    ((predecessorsFrom code416 vertices416 edges416).toList == adj416.toList) = true :=
  Eq.refl true

private theorem adjChecked416 :
    (letI := codeOrder code416; indexedPredecessors code416.graph) = adj416 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code416 vertices416 increasingRaw416,
    beq_iff_eq.mp edgesRaw416]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw416)

private theorem strict416 :
    4 * codeD code416 < (Fintype.card code416.Vertex - 6) * codeC code416 :=
  MostafaFinal.strict_of_compact code416 adj416 witness416 scaled416 2
    adjChecked416.symm bfsRaw416 scoresRaw416 marginRaw416

private theorem decoded416 : decodeKey 4 [17, 288, 293, 562, 819] = some code416 := by
  have hserial : serialCode code416 = [17, 288, 293, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code416 (by decide) (by decide +kernel)

private def code417 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 6, 0, 4].get⟩
private def adj417 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 14], [3, 10, 13], [2, 6], [5, 7], [6, 8], [7, 9], [8, 14], [4, 11], [10, 12], [11, 13], [4, 12], [3, 9]]
private def witness417 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 2), (7, 2), (6, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1)]]
private def scaled417 : Vector Nat 15 := #v[0, 26, 82, 109, 82, 34, 20, 11, 14, 26, 22, 2, 2, 22, 40]
private def vertices417 : Vector code417.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code417.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code417.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code417.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code417.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code417.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code417.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code417.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code417.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code417.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code417.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code417.extra 2))⟩]
private def edges417 : List (code417.Vertex × code417.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code417.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code417.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code417.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code417.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code417.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code417.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code417.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code417.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code417.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code417.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code417.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code417.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code417.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code417.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code417.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code417.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code417.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code417.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code417.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code417.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code417.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code417.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw417 : bfsCheck 15 (adjData adj417) (witnessData witness417) = true :=
  Eq.refl true
private theorem scoresRaw417 : scoresCheck 15 2 (witnessData witness417) scaled417.toList = true :=
  Eq.refl true
private theorem marginRaw417 : marginCheck 15 (adjData adj417) scaled417.toList = true :=
  Eq.refl true
private theorem increasingRaw417 : increasing (vertices417.toList.map (vertexKey code417)) = true :=
  Eq.refl true
private theorem edgesRaw417 : ((orderedEdges code417) == edges417) = true :=
  Eq.refl true
private theorem adjRaw417 :
    ((predecessorsFrom code417 vertices417 edges417).toList == adj417.toList) = true :=
  Eq.refl true

private theorem adjChecked417 :
    (letI := codeOrder code417; indexedPredecessors code417.graph) = adj417 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code417 vertices417 increasingRaw417,
    beq_iff_eq.mp edgesRaw417]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw417)

private theorem strict417 :
    4 * codeD code417 < (Fintype.card code417.Vertex - 6) * codeC code417 :=
  MostafaFinal.strict_of_compact code417 adj417 witness417 scaled417 2
    adjChecked417.symm bfsRaw417 scoresRaw417 marginRaw417

private theorem decoded417 : decodeKey 4 [17, 288, 294, 560, 820] = some code417 := by
  have hserial : serialCode code417 = [17, 288, 294, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code417 (by decide) (by decide +kernel)

private def code418 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 6, 1, 3].get⟩
private def adj418 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 14], [9, 11, 13], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [8, 14], [4, 12], [11, 13], [4, 12], [3, 10]]
private def witness418 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (7, 2), (8, 4), (7, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 2), (8, 4), (7, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1)]]
private def scaled418 : Vector Nat 15 := #v[0, 52, 164, 218, 134, 68, 40, 22, 28, 160, 52, 24, 2, 24, 80]
private def vertices418 : Vector code418.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code418.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code418.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code418.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code418.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code418.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code418.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code418.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code418.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code418.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code418.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code418.extra 2))⟩]
private def edges418 : List (code418.Vertex × code418.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code418.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code418.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code418.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code418.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code418.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code418.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code418.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code418.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code418.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code418.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code418.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code418.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code418.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code418.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code418.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code418.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code418.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code418.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code418.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code418.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code418.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code418.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw418 : bfsCheck 15 (adjData adj418) (witnessData witness418) = true :=
  Eq.refl true
private theorem scoresRaw418 : scoresCheck 15 4 (witnessData witness418) scaled418.toList = true :=
  Eq.refl true
private theorem marginRaw418 : marginCheck 15 (adjData adj418) scaled418.toList = true :=
  Eq.refl true
private theorem increasingRaw418 : increasing (vertices418.toList.map (vertexKey code418)) = true :=
  Eq.refl true
private theorem edgesRaw418 : ((orderedEdges code418) == edges418) = true :=
  Eq.refl true
private theorem adjRaw418 :
    ((predecessorsFrom code418 vertices418 edges418).toList == adj418.toList) = true :=
  Eq.refl true

private theorem adjChecked418 :
    (letI := codeOrder code418; indexedPredecessors code418.graph) = adj418 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code418 vertices418 increasingRaw418,
    beq_iff_eq.mp edgesRaw418]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw418)

private theorem strict418 :
    4 * codeD code418 < (Fintype.card code418.Vertex - 6) * codeC code418 :=
  MostafaFinal.strict_of_compact code418 adj418 witness418 scaled418 4
    adjChecked418.symm bfsRaw418 scoresRaw418 marginRaw418

private theorem decoded418 : decodeKey 4 [17, 288, 294, 561, 819] = some code418 := by
  have hserial : serialCode code418 = [17, 288, 294, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code418 (by decide) (by decide +kernel)

private def code419 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 7, 0, 3].get⟩
private def adj419 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 14], [3, 10, 12], [2, 6], [5, 7], [6, 8], [7, 9], [8, 13], [4, 11], [10, 12], [4, 11], [9, 14], [3, 13]]
private def witness419 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 2), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]
private def scaled419 : Vector Nat 15 := #v[0, 26, 84, 104, 67, 40, 28, 16, 12, 20, 12, 1, 12, 32, 44]
private def vertices419 : Vector code419.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code419.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code419.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code419.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code419.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code419.extra 2))⟩]
private def edges419 : List (code419.Vertex × code419.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code419.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code419.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code419.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code419.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code419.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code419.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code419.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code419.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code419.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code419.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code419.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code419.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code419.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code419.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code419.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code419.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw419 : bfsCheck 15 (adjData adj419) (witnessData witness419) = true :=
  Eq.refl true
private theorem scoresRaw419 : scoresCheck 15 2 (witnessData witness419) scaled419.toList = true :=
  Eq.refl true
private theorem marginRaw419 : marginCheck 15 (adjData adj419) scaled419.toList = true :=
  Eq.refl true
private theorem increasingRaw419 : increasing (vertices419.toList.map (vertexKey code419)) = true :=
  Eq.refl true
private theorem edgesRaw419 : ((orderedEdges code419) == edges419) = true :=
  Eq.refl true
private theorem adjRaw419 :
    ((predecessorsFrom code419 vertices419 edges419).toList == adj419.toList) = true :=
  Eq.refl true

private theorem adjChecked419 :
    (letI := codeOrder code419; indexedPredecessors code419.graph) = adj419 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code419 vertices419 increasingRaw419,
    beq_iff_eq.mp edgesRaw419]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw419)

private theorem strict419 :
    4 * codeD code419 < (Fintype.card code419.Vertex - 6) * codeC code419 :=
  MostafaFinal.strict_of_compact code419 adj419 witness419 scaled419 2
    adjChecked419.symm bfsRaw419 scoresRaw419 marginRaw419

private theorem decoded419 : decodeKey 4 [17, 288, 295, 560, 819] = some code419 := by
  have hserial : serialCode code419 = [17, 288, 295, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code419 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 293, 561, 820],
  [17, 288, 293, 562, 819],
  [17, 288, 294, 560, 820],
  [17, 288, 294, 561, 819],
  [17, 288, 295, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code415, code416, code417, code418, code419] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded415, decoded416, decoded417, decoded418, decoded419]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict415
  · exact strict416
  · exact strict417
  · exact strict418
  · exact strict419

end ScoreK4From0415To0420
