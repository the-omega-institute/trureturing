/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0375To0380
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

namespace ScoreK4From0375To0380

private def code375 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 6, 1, 3].get⟩
private def adj375 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 14], [1, 2], [9, 11, 13], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [8, 14], [4, 12], [11, 13], [4, 12], [2, 10]]
private def witness375 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 2), (8, 2), (8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1)]]
private def scaled375 : Vector Nat 15 := #v[0, 58, 106, 58, 67, 28, 16, 14, 22, 80, 32, 12, 1, 12, 44]
private def vertices375 : Vector code375.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code375.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code375.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code375.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code375.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code375.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code375.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code375.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code375.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code375.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code375.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code375.extra 2))⟩]
private def edges375 : List (code375.Vertex × code375.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code375.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code375.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code375.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code375.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code375.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code375.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code375.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code375.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code375.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code375.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code375.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code375.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code375.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code375.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code375.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code375.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code375.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code375.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code375.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code375.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code375.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code375.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw375 : bfsCheck 15 (adjData adj375) (witnessData witness375) = true :=
  Eq.refl true
private theorem scoresRaw375 : scoresCheck 15 2 (witnessData witness375) scaled375.toList = true :=
  Eq.refl true
private theorem marginRaw375 : marginCheck 15 (adjData adj375) scaled375.toList = true :=
  Eq.refl true
private theorem increasingRaw375 : increasing (vertices375.toList.map (vertexKey code375)) = true :=
  Eq.refl true
private theorem edgesRaw375 : ((orderedEdges code375) == edges375) = true :=
  Eq.refl true
private theorem adjRaw375 :
    ((predecessorsFrom code375 vertices375 edges375).toList == adj375.toList) = true :=
  Eq.refl true

private theorem adjChecked375 :
    (letI := codeOrder code375; indexedPredecessors code375.graph) = adj375 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code375 vertices375 increasingRaw375,
    beq_iff_eq.mp edgesRaw375]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw375)

private theorem strict375 :
    4 * codeD code375 < (Fintype.card code375.Vertex - 6) * codeC code375 :=
  MostafaFinal.strict_of_compact code375 adj375 witness375 scaled375 2
    adjChecked375.symm bfsRaw375 scoresRaw375 marginRaw375

private theorem decoded375 : decodeKey 4 [16, 289, 294, 561, 819] = some code375 := by
  have hserial : serialCode code375 = [16, 289, 294, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code375 (by decide) (by decide +kernel)

private def code376 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 7, 0, 3].get⟩
private def adj376 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 14], [1, 2], [2, 10, 12], [1, 6], [5, 7], [6, 8], [7, 9], [8, 13], [4, 11], [10, 12], [4, 11], [9, 14], [2, 13]]
private def witness376 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 2), (8, 4), (7, 2), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]
private def scaled376 : Vector Nat 15 := #v[0, 124, 202, 118, 134, 70, 50, 38, 42, 56, 24, 2, 24, 74, 94]
private def vertices376 : Vector code376.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code376.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code376.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code376.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code376.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code376.extra 2))⟩]
private def edges376 : List (code376.Vertex × code376.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code376.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code376.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code376.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code376.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code376.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code376.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code376.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code376.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code376.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code376.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code376.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code376.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code376.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code376.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code376.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code376.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw376 : bfsCheck 15 (adjData adj376) (witnessData witness376) = true :=
  Eq.refl true
private theorem scoresRaw376 : scoresCheck 15 4 (witnessData witness376) scaled376.toList = true :=
  Eq.refl true
private theorem marginRaw376 : marginCheck 15 (adjData adj376) scaled376.toList = true :=
  Eq.refl true
private theorem increasingRaw376 : increasing (vertices376.toList.map (vertexKey code376)) = true :=
  Eq.refl true
private theorem edgesRaw376 : ((orderedEdges code376) == edges376) = true :=
  Eq.refl true
private theorem adjRaw376 :
    ((predecessorsFrom code376 vertices376 edges376).toList == adj376.toList) = true :=
  Eq.refl true

private theorem adjChecked376 :
    (letI := codeOrder code376; indexedPredecessors code376.graph) = adj376 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code376 vertices376 increasingRaw376,
    beq_iff_eq.mp edgesRaw376]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw376)

private theorem strict376 :
    4 * codeD code376 < (Fintype.card code376.Vertex - 6) * codeC code376 :=
  MostafaFinal.strict_of_compact code376 adj376 witness376 scaled376 4
    adjChecked376.symm bfsRaw376 scoresRaw376 marginRaw376

private theorem decoded376 : decodeKey 4 [16, 289, 295, 560, 819] = some code376 := by
  have hserial : serialCode code376 = [16, 289, 295, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code376 (by decide) (by decide +kernel)

private def code377 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 0, 7].get⟩
private def adj377 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [4, 5, 7], [1, 5], [2, 8, 14], [2, 3], [1, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness377 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (3, 1), (5, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 4), (8, 4), (5, 2), (7, 2), (4, 2), (6, 2), (7, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (3, 1), (5, 1), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled377 : Vector Nat 15 := #v[0, 60, 200, 46, 214, 74, 46, 74, 88, 60, 32, 18, 32, 60, 88]
private def vertices377 : Vector code377.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code377.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code377.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code377.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code377.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code377.extra 4))⟩]
private def edges377 : List (code377.Vertex × code377.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code377.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code377.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code377.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code377.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code377.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code377.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code377.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code377.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code377.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code377.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code377.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code377.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code377.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code377.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code377.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code377.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw377 : bfsCheck 15 (adjData adj377) (witnessData witness377) = true :=
  Eq.refl true
private theorem scoresRaw377 : scoresCheck 15 4 (witnessData witness377) scaled377.toList = true :=
  Eq.refl true
private theorem marginRaw377 : marginCheck 15 (adjData adj377) scaled377.toList = true :=
  Eq.refl true
private theorem increasingRaw377 : increasing (vertices377.toList.map (vertexKey code377)) = true :=
  Eq.refl true
private theorem edgesRaw377 : ((orderedEdges code377) == edges377) = true :=
  Eq.refl true
private theorem adjRaw377 :
    ((predecessorsFrom code377 vertices377 edges377).toList == adj377.toList) = true :=
  Eq.refl true

private theorem adjChecked377 :
    (letI := codeOrder code377; indexedPredecessors code377.graph) = adj377 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code377 vertices377 increasingRaw377,
    beq_iff_eq.mp edgesRaw377]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw377)

private theorem strict377 :
    4 * codeD code377 < (Fintype.card code377.Vertex - 6) * codeC code377 :=
  MostafaFinal.strict_of_compact code377 adj377 witness377 scaled377 4
    adjChecked377.symm bfsRaw377 scoresRaw377 marginRaw377

private theorem decoded377 : decodeKey 4 [16, 290, 290, 560, 823] = some code377 := by
  have hserial : serialCode code377 = [16, 290, 290, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code377 (by decide) (by decide +kernel)

private def code378 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 1, 6].get⟩
private def adj378 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [8, 9, 14], [2, 3], [1, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness378 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (3, 1), (6, 1), (7, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (3, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled378 : Vector Nat 15 := #v[0, 30, 100, 23, 102, 37, 23, 37, 98, 38, 22, 6, 6, 22, 38]
private def vertices378 : Vector code378.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code378.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code378.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code378.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code378.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code378.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code378.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code378.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code378.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code378.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code378.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code378.extra 4))⟩]
private def edges378 : List (code378.Vertex × code378.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code378.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code378.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code378.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code378.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code378.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code378.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code378.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code378.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code378.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code378.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code378.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code378.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code378.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code378.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code378.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code378.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code378.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code378.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code378.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code378.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code378.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code378.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw378 : bfsCheck 15 (adjData adj378) (witnessData witness378) = true :=
  Eq.refl true
private theorem scoresRaw378 : scoresCheck 15 2 (witnessData witness378) scaled378.toList = true :=
  Eq.refl true
private theorem marginRaw378 : marginCheck 15 (adjData adj378) scaled378.toList = true :=
  Eq.refl true
private theorem increasingRaw378 : increasing (vertices378.toList.map (vertexKey code378)) = true :=
  Eq.refl true
private theorem edgesRaw378 : ((orderedEdges code378) == edges378) = true :=
  Eq.refl true
private theorem adjRaw378 :
    ((predecessorsFrom code378 vertices378 edges378).toList == adj378.toList) = true :=
  Eq.refl true

private theorem adjChecked378 :
    (letI := codeOrder code378; indexedPredecessors code378.graph) = adj378 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code378 vertices378 increasingRaw378,
    beq_iff_eq.mp edgesRaw378]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw378)

private theorem strict378 :
    4 * codeD code378 < (Fintype.card code378.Vertex - 6) * codeC code378 :=
  MostafaFinal.strict_of_compact code378 adj378 witness378 scaled378 2
    adjChecked378.symm bfsRaw378 scoresRaw378 marginRaw378

private theorem decoded378 : decodeKey 4 [16, 290, 290, 561, 822] = some code378 := by
  have hserial : serialCode code378 = [16, 290, 290, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code378 (by decide) (by decide +kernel)

private def code379 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 2, 5].get⟩
private def adj379 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [9, 10, 14], [2, 3], [1, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness379 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (7, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (6, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (0, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (2, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 4), (9, 4), (6, 2), (8, 2), (3, 2), (7, 2), (8, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (2, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled379 : Vector Nat 15 := #v[0, 60, 200, 46, 188, 74, 46, 74, 196, 192, 62, 26, 8, 26, 62]
private def vertices379 : Vector code379.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code379.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code379.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code379.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code379.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code379.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code379.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code379.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code379.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code379.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code379.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code379.extra 4))⟩]
private def edges379 : List (code379.Vertex × code379.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code379.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code379.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code379.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code379.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code379.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code379.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code379.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code379.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code379.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code379.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code379.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code379.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code379.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code379.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code379.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code379.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code379.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code379.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code379.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code379.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code379.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code379.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw379 : bfsCheck 15 (adjData adj379) (witnessData witness379) = true :=
  Eq.refl true
private theorem scoresRaw379 : scoresCheck 15 4 (witnessData witness379) scaled379.toList = true :=
  Eq.refl true
private theorem marginRaw379 : marginCheck 15 (adjData adj379) scaled379.toList = true :=
  Eq.refl true
private theorem increasingRaw379 : increasing (vertices379.toList.map (vertexKey code379)) = true :=
  Eq.refl true
private theorem edgesRaw379 : ((orderedEdges code379) == edges379) = true :=
  Eq.refl true
private theorem adjRaw379 :
    ((predecessorsFrom code379 vertices379 edges379).toList == adj379.toList) = true :=
  Eq.refl true

private theorem adjChecked379 :
    (letI := codeOrder code379; indexedPredecessors code379.graph) = adj379 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code379 vertices379 increasingRaw379,
    beq_iff_eq.mp edgesRaw379]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw379)

private theorem strict379 :
    4 * codeD code379 < (Fintype.card code379.Vertex - 6) * codeC code379 :=
  MostafaFinal.strict_of_compact code379 adj379 witness379 scaled379 4
    adjChecked379.symm bfsRaw379 scoresRaw379 marginRaw379

private theorem decoded379 : decodeKey 4 [16, 290, 290, 562, 821] = some code379 := by
  have hserial : serialCode code379 = [16, 290, 290, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code379 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 294, 561, 819],
  [16, 289, 295, 560, 819],
  [16, 290, 290, 560, 823],
  [16, 290, 290, 561, 822],
  [16, 290, 290, 562, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code375, code376, code377, code378, code379] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded375, decoded376, decoded377, decoded378, decoded379]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict375
  · exact strict376
  · exact strict377
  · exact strict378
  · exact strict379

end ScoreK4From0375To0380
