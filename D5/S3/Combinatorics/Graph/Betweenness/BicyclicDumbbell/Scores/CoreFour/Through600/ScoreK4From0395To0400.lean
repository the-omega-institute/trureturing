/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0395To0400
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

namespace ScoreK4From0395To0400

private def code395 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 3, 4, 0, 4].get⟩
private def adj395 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [4, 6, 10], [1, 5], [2, 11, 14], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [2, 9], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness395 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (5, 1), (4, 1), (7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (5, 1), (4, 1), (7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled395 : Vector Nat 15 := #v[0, 19, 51, 19, 41, 23, 27, 9, 13, 17, 21, 11, 1, 1, 11]
private def vertices395 : Vector code395.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code395.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code395.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code395.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code395.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code395.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code395.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code395.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code395.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code395.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code395.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code395.extra 4))⟩]
private def edges395 : List (code395.Vertex × code395.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code395.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code395.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code395.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code395.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code395.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code395.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code395.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code395.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code395.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code395.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code395.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code395.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code395.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code395.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code395.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code395.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code395.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code395.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code395.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code395.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code395.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code395.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw395 : bfsCheck 15 (adjData adj395) (witnessData witness395) = true :=
  Eq.refl true
private theorem scoresRaw395 : scoresCheck 15 1 (witnessData witness395) scaled395.toList = true :=
  Eq.refl true
private theorem marginRaw395 : marginCheck 15 (adjData adj395) scaled395.toList = true :=
  Eq.refl true
private theorem increasingRaw395 : increasing (vertices395.toList.map (vertexKey code395)) = true :=
  Eq.refl true
private theorem edgesRaw395 : ((orderedEdges code395) == edges395) = true :=
  Eq.refl true
private theorem adjRaw395 :
    ((predecessorsFrom code395 vertices395 edges395).toList == adj395.toList) = true :=
  Eq.refl true

private theorem adjChecked395 :
    (letI := codeOrder code395; indexedPredecessors code395.graph) = adj395 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code395 vertices395 increasingRaw395,
    beq_iff_eq.mp edgesRaw395]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw395)

private theorem strict395 :
    4 * codeD code395 < (Fintype.card code395.Vertex - 6) * codeC code395 :=
  MostafaFinal.strict_of_compact code395 adj395 witness395 scaled395 1
    adjChecked395.symm bfsRaw395 scoresRaw395 marginRaw395

private theorem decoded395 : decodeKey 4 [16, 291, 292, 560, 820] = some code395 := by
  have hserial : serialCode code395 = [16, 291, 292, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code395 (by decide) (by decide +kernel)

private def code396 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 3, 4, 1, 3].get⟩
private def adj396 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [6, 10, 11], [1, 5], [11, 12, 14], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [2, 9], [2, 4], [4, 13], [12, 14], [4, 13]]
private def witness396 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (5, 1), (4, 1), (7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 2), (6, 2), (5, 2), (8, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (5, 1), (4, 1), (7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled396 : Vector Nat 15 := #v[0, 38, 102, 38, 67, 46, 54, 18, 26, 34, 42, 80, 12, 1, 12]
private def vertices396 : Vector code396.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code396.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code396.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code396.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code396.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code396.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code396.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code396.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code396.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code396.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code396.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code396.extra 4))⟩]
private def edges396 : List (code396.Vertex × code396.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code396.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code396.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code396.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code396.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code396.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code396.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code396.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code396.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code396.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code396.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code396.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code396.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code396.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code396.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code396.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code396.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code396.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code396.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code396.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code396.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code396.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code396.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw396 : bfsCheck 15 (adjData adj396) (witnessData witness396) = true :=
  Eq.refl true
private theorem scoresRaw396 : scoresCheck 15 2 (witnessData witness396) scaled396.toList = true :=
  Eq.refl true
private theorem marginRaw396 : marginCheck 15 (adjData adj396) scaled396.toList = true :=
  Eq.refl true
private theorem increasingRaw396 : increasing (vertices396.toList.map (vertexKey code396)) = true :=
  Eq.refl true
private theorem edgesRaw396 : ((orderedEdges code396) == edges396) = true :=
  Eq.refl true
private theorem adjRaw396 :
    ((predecessorsFrom code396 vertices396 edges396).toList == adj396.toList) = true :=
  Eq.refl true

private theorem adjChecked396 :
    (letI := codeOrder code396; indexedPredecessors code396.graph) = adj396 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code396 vertices396 increasingRaw396,
    beq_iff_eq.mp edgesRaw396]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw396)

private theorem strict396 :
    4 * codeD code396 < (Fintype.card code396.Vertex - 6) * codeC code396 :=
  MostafaFinal.strict_of_compact code396 adj396 witness396 scaled396 2
    adjChecked396.symm bfsRaw396 scoresRaw396 marginRaw396

private theorem decoded396 : decodeKey 4 [16, 291, 292, 561, 819] = some code396 := by
  have hserial : serialCode code396 = [16, 291, 292, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code396 (by decide) (by decide +kernel)

private def code397 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 3, 5, 0, 3].get⟩
private def adj397 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [4, 6, 11], [1, 5], [2, 12, 14], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 11], [2, 10], [4, 13], [12, 14], [4, 13]]
private def witness397 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (5, 2), (2, 1), (6, 2), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (5, 2), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (5, 2), (4, 2), (8, 4), (7, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled397 : Vector Nat 15 := #v[0, 92, 194, 86, 134, 98, 110, 46, 50, 62, 74, 88, 24, 2, 24]
private def vertices397 : Vector code397.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code397.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code397.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code397.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code397.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code397.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code397.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code397.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code397.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code397.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code397.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code397.extra 4))⟩]
private def edges397 : List (code397.Vertex × code397.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code397.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code397.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code397.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code397.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code397.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code397.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code397.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code397.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code397.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code397.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code397.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code397.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code397.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code397.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code397.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code397.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code397.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code397.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code397.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code397.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code397.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code397.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw397 : bfsCheck 15 (adjData adj397) (witnessData witness397) = true :=
  Eq.refl true
private theorem scoresRaw397 : scoresCheck 15 4 (witnessData witness397) scaled397.toList = true :=
  Eq.refl true
private theorem marginRaw397 : marginCheck 15 (adjData adj397) scaled397.toList = true :=
  Eq.refl true
private theorem increasingRaw397 : increasing (vertices397.toList.map (vertexKey code397)) = true :=
  Eq.refl true
private theorem edgesRaw397 : ((orderedEdges code397) == edges397) = true :=
  Eq.refl true
private theorem adjRaw397 :
    ((predecessorsFrom code397 vertices397 edges397).toList == adj397.toList) = true :=
  Eq.refl true

private theorem adjChecked397 :
    (letI := codeOrder code397; indexedPredecessors code397.graph) = adj397 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code397 vertices397 increasingRaw397,
    beq_iff_eq.mp edgesRaw397]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw397)

private theorem strict397 :
    4 * codeD code397 < (Fintype.card code397.Vertex - 6) * codeC code397 :=
  MostafaFinal.strict_of_compact code397 adj397 witness397 scaled397 4
    adjChecked397.symm bfsRaw397 scoresRaw397 marginRaw397

private theorem decoded397 : decodeKey 4 [16, 291, 293, 560, 819] = some code397 := by
  have hserial : serialCode code397 = [16, 291, 293, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code397 (by decide) (by decide +kernel)

private def code398 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 4, 4, 0, 3].get⟩
private def adj398 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [4, 10, 11], [1, 5], [2, 12, 14], [3, 6], [5, 10], [1, 8], [7, 9], [8, 11], [2, 6], [2, 9], [4, 13], [12, 14], [4, 13]]
private def witness398 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (7, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (6, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(6, 2), (5, 2), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (2, 1), (6, 1), (1, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (3, 2), (7, 2), (2, 2), (6, 2), (5, 2), (7, 2), (6, 2), (5, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (2, 1), (6, 1), (1, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled398 : Vector Nat 15 := #v[0, 84, 192, 62, 134, 74, 86, 62, 74, 86, 98, 98, 24, 2, 24]
private def vertices398 : Vector code398.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code398.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code398.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code398.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code398.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code398.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code398.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code398.extra 1))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code398.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code398.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code398.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code398.extra 4))⟩]
private def edges398 : List (code398.Vertex × code398.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code398.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code398.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code398.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code398.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code398.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code398.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code398.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code398.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code398.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code398.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code398.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code398.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code398.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code398.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code398.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code398.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code398.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code398.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code398.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code398.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code398.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code398.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw398 : bfsCheck 15 (adjData adj398) (witnessData witness398) = true :=
  Eq.refl true
private theorem scoresRaw398 : scoresCheck 15 4 (witnessData witness398) scaled398.toList = true :=
  Eq.refl true
private theorem marginRaw398 : marginCheck 15 (adjData adj398) scaled398.toList = true :=
  Eq.refl true
private theorem increasingRaw398 : increasing (vertices398.toList.map (vertexKey code398)) = true :=
  Eq.refl true
private theorem edgesRaw398 : ((orderedEdges code398) == edges398) = true :=
  Eq.refl true
private theorem adjRaw398 :
    ((predecessorsFrom code398 vertices398 edges398).toList == adj398.toList) = true :=
  Eq.refl true

private theorem adjChecked398 :
    (letI := codeOrder code398; indexedPredecessors code398.graph) = adj398 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code398 vertices398 increasingRaw398,
    beq_iff_eq.mp edgesRaw398]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw398)

private theorem strict398 :
    4 * codeD code398 < (Fintype.card code398.Vertex - 6) * codeC code398 :=
  MostafaFinal.strict_of_compact code398 adj398 witness398 scaled398 4
    adjChecked398.symm bfsRaw398 scoresRaw398 marginRaw398

private theorem decoded398 : decodeKey 4 [16, 292, 292, 560, 819] = some code398 := by
  have hserial : serialCode code398 = [16, 292, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code398 (by decide) (by decide +kernel)

private def code399 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 0, 8].get⟩
private def adj399 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 7, 14], [2, 6], [3, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness399 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled399 : Vector Nat 15 := #v[0, 26, 58, 93, 108, 3, 10, 48, 36, 24, 12, 12, 24, 36, 48]
private def vertices399 : Vector code399.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code399.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code399.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code399.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code399.extra 4))⟩]
private def edges399 : List (code399.Vertex × code399.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code399.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code399.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code399.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code399.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code399.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code399.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code399.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code399.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code399.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code399.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code399.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code399.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code399.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code399.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code399.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw399 : bfsCheck 15 (adjData adj399) (witnessData witness399) = true :=
  Eq.refl true
private theorem scoresRaw399 : scoresCheck 15 2 (witnessData witness399) scaled399.toList = true :=
  Eq.refl true
private theorem marginRaw399 : marginCheck 15 (adjData adj399) scaled399.toList = true :=
  Eq.refl true
private theorem increasingRaw399 : increasing (vertices399.toList.map (vertexKey code399)) = true :=
  Eq.refl true
private theorem edgesRaw399 : ((orderedEdges code399) == edges399) = true :=
  Eq.refl true
private theorem adjRaw399 :
    ((predecessorsFrom code399 vertices399 edges399).toList == adj399.toList) = true :=
  Eq.refl true

private theorem adjChecked399 :
    (letI := codeOrder code399; indexedPredecessors code399.graph) = adj399 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code399 vertices399 increasingRaw399,
    beq_iff_eq.mp edgesRaw399]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw399)

private theorem strict399 :
    4 * codeD code399 < (Fintype.card code399.Vertex - 6) * codeC code399 :=
  MostafaFinal.strict_of_compact code399 adj399 witness399 scaled399 2
    adjChecked399.symm bfsRaw399 scoresRaw399 marginRaw399

private theorem decoded399 : decodeKey 4 [17, 288, 290, 560, 824] = some code399 := by
  have hserial : serialCode code399 = [17, 288, 290, 560, 824] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code399 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 291, 292, 560, 820],
  [16, 291, 292, 561, 819],
  [16, 291, 293, 560, 819],
  [16, 292, 292, 560, 819],
  [17, 288, 290, 560, 824]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code395, code396, code397, code398, code399] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded395, decoded396, decoded397, decoded398, decoded399]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict395
  · exact strict396
  · exact strict397
  · exact strict398
  · exact strict399

end ScoreK4From0395To0400
