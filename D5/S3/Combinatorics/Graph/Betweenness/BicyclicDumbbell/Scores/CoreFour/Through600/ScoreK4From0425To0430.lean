/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0425To0430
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

namespace ScoreK4From0425To0430

private def code425 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 5, 3].get⟩
private def adj425 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [11, 12, 14], [2, 3], [3, 8], [7, 9], [8, 10], [9, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness425 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (10, 2), (3, 1), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2), (11, 2), (12, 4), (11, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (9, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (8, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (6, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (7, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (0, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (7, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (5, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(11, 2), (10, 2), (9, 2), (7, 1), (8, 1), (1, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(12, 4), (11, 4), (10, 4), (8, 2), (9, 2), (2, 2), (9, 2), (7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(11, 2), (10, 2), (9, 2), (7, 1), (8, 1), (1, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled425 : Vector Nat 15 := #v[0, 52, 98, 182, 60, 134, 60, 192, 196, 192, 180, 160, 24, 2, 24]
private def vertices425 : Vector code425.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code425.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code425.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code425.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code425.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code425.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code425.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code425.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code425.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code425.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code425.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code425.extra 4))⟩]
private def edges425 : List (code425.Vertex × code425.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code425.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code425.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code425.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code425.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code425.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code425.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code425.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code425.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code425.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code425.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code425.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code425.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code425.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code425.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code425.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code425.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code425.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code425.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code425.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code425.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code425.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code425.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw425 : bfsCheck 15 (adjData adj425) (witnessData witness425) = true :=
  Eq.refl true
private theorem scoresRaw425 : scoresCheck 15 4 (witnessData witness425) scaled425.toList = true :=
  Eq.refl true
private theorem marginRaw425 : marginCheck 15 (adjData adj425) scaled425.toList = true :=
  Eq.refl true
private theorem increasingRaw425 : increasing (vertices425.toList.map (vertexKey code425)) = true :=
  Eq.refl true
private theorem edgesRaw425 : ((orderedEdges code425) == edges425) = true :=
  Eq.refl true
private theorem adjRaw425 :
    ((predecessorsFrom code425 vertices425 edges425).toList == adj425.toList) = true :=
  Eq.refl true

private theorem adjChecked425 :
    (letI := codeOrder code425; indexedPredecessors code425.graph) = adj425 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code425 vertices425 increasingRaw425,
    beq_iff_eq.mp edgesRaw425]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw425)

private theorem strict425 :
    4 * codeD code425 < (Fintype.card code425.Vertex - 6) * codeC code425 :=
  MostafaFinal.strict_of_compact code425 adj425 witness425 scaled425 4
    adjChecked425.symm bfsRaw425 scoresRaw425 marginRaw425

private theorem decoded425 : decodeKey 4 [17, 289, 289, 565, 819] = some code425 := by
  have hserial : serialCode code425 = [17, 289, 289, 565, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code425 (by decide) (by decide +kernel)

private def code426 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 0, 7].get⟩
private def adj426 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 8, 14], [2, 7], [3, 6], [5, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness426 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 2), (8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (7, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled426 : Vector Nat 15 := #v[0, 26, 50, 98, 54, 107, 6, 18, 44, 30, 16, 9, 16, 30, 44]
private def vertices426 : Vector code426.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code426.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code426.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code426.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code426.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code426.extra 4))⟩]
private def edges426 : List (code426.Vertex × code426.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code426.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code426.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code426.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code426.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code426.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code426.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code426.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code426.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code426.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code426.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code426.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code426.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code426.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code426.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code426.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code426.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw426 : bfsCheck 15 (adjData adj426) (witnessData witness426) = true :=
  Eq.refl true
private theorem scoresRaw426 : scoresCheck 15 2 (witnessData witness426) scaled426.toList = true :=
  Eq.refl true
private theorem marginRaw426 : marginCheck 15 (adjData adj426) scaled426.toList = true :=
  Eq.refl true
private theorem increasingRaw426 : increasing (vertices426.toList.map (vertexKey code426)) = true :=
  Eq.refl true
private theorem edgesRaw426 : ((orderedEdges code426) == edges426) = true :=
  Eq.refl true
private theorem adjRaw426 :
    ((predecessorsFrom code426 vertices426 edges426).toList == adj426.toList) = true :=
  Eq.refl true

private theorem adjChecked426 :
    (letI := codeOrder code426; indexedPredecessors code426.graph) = adj426 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code426 vertices426 increasingRaw426,
    beq_iff_eq.mp edgesRaw426]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw426)

private theorem strict426 :
    4 * codeD code426 < (Fintype.card code426.Vertex - 6) * codeC code426 :=
  MostafaFinal.strict_of_compact code426 adj426 witness426 scaled426 2
    adjChecked426.symm bfsRaw426 scoresRaw426 marginRaw426

private theorem decoded426 : decodeKey 4 [17, 289, 290, 560, 823] = some code426 := by
  have hserial : serialCode code426 = [17, 289, 290, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code426 (by decide) (by decide +kernel)

private def code427 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 1, 6].get⟩
private def adj427 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [8, 9, 14], [2, 7], [3, 6], [3, 5], [5, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness427 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled427 : Vector Nat 15 := #v[0, 13, 25, 49, 27, 51, 3, 9, 49, 19, 11, 3, 3, 11, 19]
private def vertices427 : Vector code427.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code427.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code427.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code427.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code427.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code427.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code427.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code427.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code427.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code427.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code427.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code427.extra 4))⟩]
private def edges427 : List (code427.Vertex × code427.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code427.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code427.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code427.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code427.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code427.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code427.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code427.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code427.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code427.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code427.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code427.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code427.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code427.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code427.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code427.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code427.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code427.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code427.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code427.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code427.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code427.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code427.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw427 : bfsCheck 15 (adjData adj427) (witnessData witness427) = true :=
  Eq.refl true
private theorem scoresRaw427 : scoresCheck 15 1 (witnessData witness427) scaled427.toList = true :=
  Eq.refl true
private theorem marginRaw427 : marginCheck 15 (adjData adj427) scaled427.toList = true :=
  Eq.refl true
private theorem increasingRaw427 : increasing (vertices427.toList.map (vertexKey code427)) = true :=
  Eq.refl true
private theorem edgesRaw427 : ((orderedEdges code427) == edges427) = true :=
  Eq.refl true
private theorem adjRaw427 :
    ((predecessorsFrom code427 vertices427 edges427).toList == adj427.toList) = true :=
  Eq.refl true

private theorem adjChecked427 :
    (letI := codeOrder code427; indexedPredecessors code427.graph) = adj427 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code427 vertices427 increasingRaw427,
    beq_iff_eq.mp edgesRaw427]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw427)

private theorem strict427 :
    4 * codeD code427 < (Fintype.card code427.Vertex - 6) * codeC code427 :=
  MostafaFinal.strict_of_compact code427 adj427 witness427 scaled427 1
    adjChecked427.symm bfsRaw427 scoresRaw427 marginRaw427

private theorem decoded427 : decodeKey 4 [17, 289, 290, 561, 822] = some code427 := by
  have hserial : serialCode code427 = [17, 289, 290, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code427 (by decide) (by decide +kernel)

private def code428 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 2, 5].get⟩
private def adj428 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [9, 10, 14], [2, 7], [3, 6], [3, 9], [5, 8], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness428 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 2), (9, 2), (8, 2), (6, 2), (7, 2), (3, 2), (8, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled428 : Vector Nat 15 := #v[0, 26, 50, 98, 54, 94, 6, 18, 98, 96, 31, 13, 4, 13, 31]
private def vertices428 : Vector code428.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code428.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code428.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code428.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code428.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code428.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code428.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code428.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code428.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code428.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code428.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code428.extra 4))⟩]
private def edges428 : List (code428.Vertex × code428.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code428.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code428.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code428.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code428.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code428.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code428.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code428.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code428.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code428.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code428.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code428.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code428.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code428.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code428.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code428.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code428.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code428.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code428.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code428.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code428.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code428.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code428.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw428 : bfsCheck 15 (adjData adj428) (witnessData witness428) = true :=
  Eq.refl true
private theorem scoresRaw428 : scoresCheck 15 2 (witnessData witness428) scaled428.toList = true :=
  Eq.refl true
private theorem marginRaw428 : marginCheck 15 (adjData adj428) scaled428.toList = true :=
  Eq.refl true
private theorem increasingRaw428 : increasing (vertices428.toList.map (vertexKey code428)) = true :=
  Eq.refl true
private theorem edgesRaw428 : ((orderedEdges code428) == edges428) = true :=
  Eq.refl true
private theorem adjRaw428 :
    ((predecessorsFrom code428 vertices428 edges428).toList == adj428.toList) = true :=
  Eq.refl true

private theorem adjChecked428 :
    (letI := codeOrder code428; indexedPredecessors code428.graph) = adj428 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code428 vertices428 increasingRaw428,
    beq_iff_eq.mp edgesRaw428]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw428)

private theorem strict428 :
    4 * codeD code428 < (Fintype.card code428.Vertex - 6) * codeC code428 :=
  MostafaFinal.strict_of_compact code428 adj428 witness428 scaled428 2
    adjChecked428.symm bfsRaw428 scoresRaw428 marginRaw428

private theorem decoded428 : decodeKey 4 [17, 289, 290, 562, 821] = some code428 := by
  have hserial : serialCode code428 = [17, 289, 290, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code428 (by decide) (by decide +kernel)

private def code429 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 3, 4].get⟩
private def adj429 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [10, 11, 14], [2, 7], [3, 6], [3, 9], [8, 10], [5, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness429 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (8, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (8, 1), (6, 1), (7, 1), (2, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (8, 1), (6, 1), (7, 1), (2, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled429 : Vector Nat 15 := #v[0, 13, 25, 49, 27, 41, 3, 9, 49, 48, 45, 11, 1, 1, 11]
private def vertices429 : Vector code429.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code429.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code429.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code429.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code429.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code429.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code429.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code429.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code429.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code429.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code429.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code429.extra 4))⟩]
private def edges429 : List (code429.Vertex × code429.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code429.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code429.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code429.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code429.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code429.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code429.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code429.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code429.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code429.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code429.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code429.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code429.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code429.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code429.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code429.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code429.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code429.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code429.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code429.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code429.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code429.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code429.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw429 : bfsCheck 15 (adjData adj429) (witnessData witness429) = true :=
  Eq.refl true
private theorem scoresRaw429 : scoresCheck 15 1 (witnessData witness429) scaled429.toList = true :=
  Eq.refl true
private theorem marginRaw429 : marginCheck 15 (adjData adj429) scaled429.toList = true :=
  Eq.refl true
private theorem increasingRaw429 : increasing (vertices429.toList.map (vertexKey code429)) = true :=
  Eq.refl true
private theorem edgesRaw429 : ((orderedEdges code429) == edges429) = true :=
  Eq.refl true
private theorem adjRaw429 :
    ((predecessorsFrom code429 vertices429 edges429).toList == adj429.toList) = true :=
  Eq.refl true

private theorem adjChecked429 :
    (letI := codeOrder code429; indexedPredecessors code429.graph) = adj429 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code429 vertices429 increasingRaw429,
    beq_iff_eq.mp edgesRaw429]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw429)

private theorem strict429 :
    4 * codeD code429 < (Fintype.card code429.Vertex - 6) * codeC code429 :=
  MostafaFinal.strict_of_compact code429 adj429 witness429 scaled429 1
    adjChecked429.symm bfsRaw429 scoresRaw429 marginRaw429

private theorem decoded429 : decodeKey 4 [17, 289, 290, 563, 820] = some code429 := by
  have hserial : serialCode code429 = [17, 289, 290, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code429 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 289, 565, 819],
  [17, 289, 290, 560, 823],
  [17, 289, 290, 561, 822],
  [17, 289, 290, 562, 821],
  [17, 289, 290, 563, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code425, code426, code427, code428, code429] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded425, decoded426, decoded427, decoded428, decoded429]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict425
  · exact strict426
  · exact strict427
  · exact strict428
  · exact strict429

end ScoreK4From0425To0430
