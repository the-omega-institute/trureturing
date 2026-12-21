/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0370To0375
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

namespace ScoreK4From0370To0375

private def code370 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 3, 3].get⟩
private def adj370 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [11, 12, 14], [1, 6], [5, 7], [6, 8], [2, 7], [2, 10], [9, 11], [4, 10], [4, 13], [12, 14], [4, 13]]
private def witness370 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (7, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (8, 1), (8, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (2, 2), (9, 2), (9, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (8, 1), (8, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled370 : Vector Nat 15 := #v[0, 46, 106, 52, 67, 10, 8, 20, 34, 96, 90, 80, 12, 1, 12]
private def vertices370 : Vector code370.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code370.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code370.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code370.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code370.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code370.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code370.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code370.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code370.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code370.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code370.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code370.extra 4))⟩]
private def edges370 : List (code370.Vertex × code370.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code370.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code370.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code370.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code370.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code370.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code370.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code370.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code370.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code370.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code370.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code370.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code370.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code370.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code370.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code370.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code370.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code370.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code370.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code370.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code370.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code370.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code370.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw370 : bfsCheck 15 (adjData adj370) (witnessData witness370) = true :=
  Eq.refl true
private theorem scoresRaw370 : scoresCheck 15 2 (witnessData witness370) scaled370.toList = true :=
  Eq.refl true
private theorem marginRaw370 : marginCheck 15 (adjData adj370) scaled370.toList = true :=
  Eq.refl true
private theorem increasingRaw370 : increasing (vertices370.toList.map (vertexKey code370)) = true :=
  Eq.refl true
private theorem edgesRaw370 : ((orderedEdges code370) == edges370) = true :=
  Eq.refl true
private theorem adjRaw370 :
    ((predecessorsFrom code370 vertices370 edges370).toList == adj370.toList) = true :=
  Eq.refl true

private theorem adjChecked370 :
    (letI := codeOrder code370; indexedPredecessors code370.graph) = adj370 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code370 vertices370 increasingRaw370,
    beq_iff_eq.mp edgesRaw370]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw370)

private theorem strict370 :
    4 * codeD code370 < (Fintype.card code370.Vertex - 6) * codeC code370 :=
  MostafaFinal.strict_of_compact code370 adj370 witness370 scaled370 2
    adjChecked370.symm bfsRaw370 scoresRaw370 marginRaw370

private theorem decoded370 : decodeKey 4 [16, 289, 292, 563, 819] = some code370 := by
  have hserial : serialCode code370 = [16, 289, 292, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code370 (by decide) (by decide +kernel)

private def code371 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 5, 0, 5].get⟩
private def adj371 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 10, 14], [1, 6], [5, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness371 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled371 : Vector Nat 15 := #v[0, 106, 216, 112, 188, 40, 24, 32, 54, 80, 62, 26, 8, 26, 62]
private def vertices371 : Vector code371.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code371.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code371.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code371.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code371.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code371.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code371.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code371.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code371.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code371.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code371.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code371.extra 4))⟩]
private def edges371 : List (code371.Vertex × code371.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code371.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code371.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code371.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code371.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code371.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code371.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code371.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code371.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code371.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code371.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code371.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code371.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code371.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code371.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code371.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code371.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code371.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code371.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code371.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code371.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code371.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code371.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw371 : bfsCheck 15 (adjData adj371) (witnessData witness371) = true :=
  Eq.refl true
private theorem scoresRaw371 : scoresCheck 15 4 (witnessData witness371) scaled371.toList = true :=
  Eq.refl true
private theorem marginRaw371 : marginCheck 15 (adjData adj371) scaled371.toList = true :=
  Eq.refl true
private theorem increasingRaw371 : increasing (vertices371.toList.map (vertexKey code371)) = true :=
  Eq.refl true
private theorem edgesRaw371 : ((orderedEdges code371) == edges371) = true :=
  Eq.refl true
private theorem adjRaw371 :
    ((predecessorsFrom code371 vertices371 edges371).toList == adj371.toList) = true :=
  Eq.refl true

private theorem adjChecked371 :
    (letI := codeOrder code371; indexedPredecessors code371.graph) = adj371 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code371 vertices371 increasingRaw371,
    beq_iff_eq.mp edgesRaw371]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw371)

private theorem strict371 :
    4 * codeD code371 < (Fintype.card code371.Vertex - 6) * codeC code371 :=
  MostafaFinal.strict_of_compact code371 adj371 witness371 scaled371 4
    adjChecked371.symm bfsRaw371 scoresRaw371 marginRaw371

private theorem decoded371 : decodeKey 4 [16, 289, 293, 560, 821] = some code371 := by
  have hserial : serialCode code371 = [16, 289, 293, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code371 (by decide) (by decide +kernel)

private def code372 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 5, 1, 4].get⟩
private def adj372 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 10], [1, 2], [9, 11, 14], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [2, 8], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness372 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled372 : Vector Nat 15 := #v[0, 53, 108, 56, 82, 20, 12, 16, 27, 90, 40, 22, 2, 2, 22]
private def vertices372 : Vector code372.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code372.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code372.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code372.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code372.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code372.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code372.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code372.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code372.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code372.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code372.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code372.extra 4))⟩]
private def edges372 : List (code372.Vertex × code372.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code372.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code372.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code372.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code372.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code372.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code372.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code372.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code372.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code372.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code372.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code372.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code372.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code372.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code372.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code372.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code372.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code372.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code372.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code372.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code372.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code372.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code372.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw372 : bfsCheck 15 (adjData adj372) (witnessData witness372) = true :=
  Eq.refl true
private theorem scoresRaw372 : scoresCheck 15 2 (witnessData witness372) scaled372.toList = true :=
  Eq.refl true
private theorem marginRaw372 : marginCheck 15 (adjData adj372) scaled372.toList = true :=
  Eq.refl true
private theorem increasingRaw372 : increasing (vertices372.toList.map (vertexKey code372)) = true :=
  Eq.refl true
private theorem edgesRaw372 : ((orderedEdges code372) == edges372) = true :=
  Eq.refl true
private theorem adjRaw372 :
    ((predecessorsFrom code372 vertices372 edges372).toList == adj372.toList) = true :=
  Eq.refl true

private theorem adjChecked372 :
    (letI := codeOrder code372; indexedPredecessors code372.graph) = adj372 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code372 vertices372 increasingRaw372,
    beq_iff_eq.mp edgesRaw372]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw372)

private theorem strict372 :
    4 * codeD code372 < (Fintype.card code372.Vertex - 6) * codeC code372 :=
  MostafaFinal.strict_of_compact code372 adj372 witness372 scaled372 2
    adjChecked372.symm bfsRaw372 scoresRaw372 marginRaw372

private theorem decoded372 : decodeKey 4 [16, 289, 293, 561, 820] = some code372 := by
  have hserial : serialCode code372 = [16, 289, 293, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code372 (by decide) (by decide +kernel)

private def code373 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 5, 2, 3].get⟩
private def adj373 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [10, 12, 14], [1, 6], [5, 7], [6, 8], [7, 11], [2, 10], [4, 9], [2, 8], [4, 13], [12, 14], [4, 13]]
private def witness373 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 2), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (7, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (3, 1), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (6, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (8, 2), (9, 4), (8, 2), (7, 2), (4, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled373 : Vector Nat 15 := #v[0, 106, 216, 112, 134, 40, 24, 32, 54, 180, 160, 80, 24, 2, 24]
private def vertices373 : Vector code373.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code373.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code373.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code373.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code373.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code373.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code373.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code373.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code373.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code373.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code373.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code373.extra 4))⟩]
private def edges373 : List (code373.Vertex × code373.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code373.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code373.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code373.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code373.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code373.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code373.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code373.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code373.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code373.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code373.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code373.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code373.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code373.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code373.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code373.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code373.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code373.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code373.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code373.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code373.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code373.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code373.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw373 : bfsCheck 15 (adjData adj373) (witnessData witness373) = true :=
  Eq.refl true
private theorem scoresRaw373 : scoresCheck 15 4 (witnessData witness373) scaled373.toList = true :=
  Eq.refl true
private theorem marginRaw373 : marginCheck 15 (adjData adj373) scaled373.toList = true :=
  Eq.refl true
private theorem increasingRaw373 : increasing (vertices373.toList.map (vertexKey code373)) = true :=
  Eq.refl true
private theorem edgesRaw373 : ((orderedEdges code373) == edges373) = true :=
  Eq.refl true
private theorem adjRaw373 :
    ((predecessorsFrom code373 vertices373 edges373).toList == adj373.toList) = true :=
  Eq.refl true

private theorem adjChecked373 :
    (letI := codeOrder code373; indexedPredecessors code373.graph) = adj373 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code373 vertices373 increasingRaw373,
    beq_iff_eq.mp edgesRaw373]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw373)

private theorem strict373 :
    4 * codeD code373 < (Fintype.card code373.Vertex - 6) * codeC code373 :=
  MostafaFinal.strict_of_compact code373 adj373 witness373 scaled373 4
    adjChecked373.symm bfsRaw373 scoresRaw373 marginRaw373

private theorem decoded373 : decodeKey 4 [16, 289, 293, 562, 819] = some code373 := by
  have hserial : serialCode code373 = [16, 289, 293, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code373 (by decide) (by decide +kernel)

private def code374 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 6, 0, 4].get⟩
private def adj374 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 14], [1, 2], [2, 10, 13], [1, 6], [5, 7], [6, 8], [7, 9], [8, 14], [4, 11], [10, 12], [11, 13], [4, 12], [2, 9]]
private def witness374 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1)]]
private def scaled374 : Vector Nat 15 := #v[0, 29, 53, 29, 41, 14, 8, 7, 11, 16, 11, 1, 1, 11, 22]
private def vertices374 : Vector code374.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code374.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code374.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code374.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code374.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code374.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code374.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code374.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code374.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code374.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code374.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code374.extra 2))⟩]
private def edges374 : List (code374.Vertex × code374.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code374.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code374.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code374.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code374.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code374.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code374.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code374.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code374.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code374.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code374.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code374.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code374.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code374.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code374.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code374.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code374.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code374.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code374.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code374.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code374.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code374.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code374.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw374 : bfsCheck 15 (adjData adj374) (witnessData witness374) = true :=
  Eq.refl true
private theorem scoresRaw374 : scoresCheck 15 1 (witnessData witness374) scaled374.toList = true :=
  Eq.refl true
private theorem marginRaw374 : marginCheck 15 (adjData adj374) scaled374.toList = true :=
  Eq.refl true
private theorem increasingRaw374 : increasing (vertices374.toList.map (vertexKey code374)) = true :=
  Eq.refl true
private theorem edgesRaw374 : ((orderedEdges code374) == edges374) = true :=
  Eq.refl true
private theorem adjRaw374 :
    ((predecessorsFrom code374 vertices374 edges374).toList == adj374.toList) = true :=
  Eq.refl true

private theorem adjChecked374 :
    (letI := codeOrder code374; indexedPredecessors code374.graph) = adj374 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code374 vertices374 increasingRaw374,
    beq_iff_eq.mp edgesRaw374]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw374)

private theorem strict374 :
    4 * codeD code374 < (Fintype.card code374.Vertex - 6) * codeC code374 :=
  MostafaFinal.strict_of_compact code374 adj374 witness374 scaled374 1
    adjChecked374.symm bfsRaw374 scoresRaw374 marginRaw374

private theorem decoded374 : decodeKey 4 [16, 289, 294, 560, 820] = some code374 := by
  have hserial : serialCode code374 = [16, 289, 294, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code374 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 292, 563, 819],
  [16, 289, 293, 560, 821],
  [16, 289, 293, 561, 820],
  [16, 289, 293, 562, 819],
  [16, 289, 294, 560, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code370, code371, code372, code373, code374] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded370, decoded371, decoded372, decoded373, decoded374]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict370
  · exact strict371
  · exact strict372
  · exact strict373
  · exact strict374

end ScoreK4From0370To0375
