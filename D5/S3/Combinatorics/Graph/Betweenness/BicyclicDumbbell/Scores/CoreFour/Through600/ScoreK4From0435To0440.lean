/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0435To0440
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

namespace ScoreK4From0435To0440

private def code435 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 4, 0, 5].get⟩
private def adj435 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 10, 14], [2, 7], [6, 8], [7, 9], [3, 8], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness435 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (7, 2), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled435 : Vector Nat 15 := #v[0, 26, 66, 106, 62, 94, 14, 10, 18, 30, 31, 13, 4, 13, 31]
private def vertices435 : Vector code435.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code435.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code435.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code435.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code435.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code435.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code435.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code435.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code435.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code435.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code435.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code435.extra 4))⟩]
private def edges435 : List (code435.Vertex × code435.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code435.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code435.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code435.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code435.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code435.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code435.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code435.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code435.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code435.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code435.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code435.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code435.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code435.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code435.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code435.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code435.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code435.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code435.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code435.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code435.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code435.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code435.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw435 : bfsCheck 15 (adjData adj435) (witnessData witness435) = true :=
  Eq.refl true
private theorem scoresRaw435 : scoresCheck 15 2 (witnessData witness435) scaled435.toList = true :=
  Eq.refl true
private theorem marginRaw435 : marginCheck 15 (adjData adj435) scaled435.toList = true :=
  Eq.refl true
private theorem increasingRaw435 : increasing (vertices435.toList.map (vertexKey code435)) = true :=
  Eq.refl true
private theorem edgesRaw435 : ((orderedEdges code435) == edges435) = true :=
  Eq.refl true
private theorem adjRaw435 :
    ((predecessorsFrom code435 vertices435 edges435).toList == adj435.toList) = true :=
  Eq.refl true

private theorem adjChecked435 :
    (letI := codeOrder code435; indexedPredecessors code435.graph) = adj435 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code435 vertices435 increasingRaw435,
    beq_iff_eq.mp edgesRaw435]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw435)

private theorem strict435 :
    4 * codeD code435 < (Fintype.card code435.Vertex - 6) * codeC code435 :=
  MostafaFinal.strict_of_compact code435 adj435 witness435 scaled435 2
    adjChecked435.symm bfsRaw435 scoresRaw435 marginRaw435

private theorem decoded435 : decodeKey 4 [17, 289, 292, 560, 821] = some code435 := by
  have hserial : serialCode code435 = [17, 289, 292, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code435 (by decide) (by decide +kernel)

private def code436 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 4, 1, 4].get⟩
private def adj436 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 10], [2, 3], [10, 11, 14], [2, 7], [6, 8], [7, 9], [3, 8], [3, 5], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness436 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled436 : Vector Nat 15 := #v[0, 13, 33, 53, 31, 41, 7, 5, 9, 15, 45, 11, 1, 1, 11]
private def vertices436 : Vector code436.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code436.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code436.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code436.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code436.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code436.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code436.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code436.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code436.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code436.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code436.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code436.extra 4))⟩]
private def edges436 : List (code436.Vertex × code436.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code436.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code436.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code436.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code436.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code436.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code436.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code436.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code436.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code436.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code436.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code436.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code436.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code436.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code436.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code436.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code436.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code436.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code436.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code436.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code436.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code436.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code436.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw436 : bfsCheck 15 (adjData adj436) (witnessData witness436) = true :=
  Eq.refl true
private theorem scoresRaw436 : scoresCheck 15 1 (witnessData witness436) scaled436.toList = true :=
  Eq.refl true
private theorem marginRaw436 : marginCheck 15 (adjData adj436) scaled436.toList = true :=
  Eq.refl true
private theorem increasingRaw436 : increasing (vertices436.toList.map (vertexKey code436)) = true :=
  Eq.refl true
private theorem edgesRaw436 : ((orderedEdges code436) == edges436) = true :=
  Eq.refl true
private theorem adjRaw436 :
    ((predecessorsFrom code436 vertices436 edges436).toList == adj436.toList) = true :=
  Eq.refl true

private theorem adjChecked436 :
    (letI := codeOrder code436; indexedPredecessors code436.graph) = adj436 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code436 vertices436 increasingRaw436,
    beq_iff_eq.mp edgesRaw436]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw436)

private theorem strict436 :
    4 * codeD code436 < (Fintype.card code436.Vertex - 6) * codeC code436 :=
  MostafaFinal.strict_of_compact code436 adj436 witness436 scaled436 1
    adjChecked436.symm bfsRaw436 scoresRaw436 marginRaw436

private theorem decoded436 : decodeKey 4 [17, 289, 292, 561, 820] = some code436 := by
  have hserial : serialCode code436 = [17, 289, 292, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code436 (by decide) (by decide +kernel)

private def code437 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 4, 2, 3].get⟩
private def adj437 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 10], [2, 3], [11, 12, 14], [2, 7], [6, 8], [7, 9], [3, 8], [3, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness437 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (8, 2), (8, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled437 : Vector Nat 15 := #v[0, 26, 66, 106, 62, 67, 14, 10, 18, 30, 90, 80, 12, 1, 12]
private def vertices437 : Vector code437.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code437.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code437.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code437.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code437.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code437.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code437.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code437.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code437.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code437.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code437.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code437.extra 4))⟩]
private def edges437 : List (code437.Vertex × code437.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code437.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code437.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code437.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code437.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code437.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code437.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code437.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code437.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code437.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code437.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code437.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code437.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code437.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code437.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code437.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code437.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code437.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code437.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code437.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code437.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code437.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code437.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw437 : bfsCheck 15 (adjData adj437) (witnessData witness437) = true :=
  Eq.refl true
private theorem scoresRaw437 : scoresCheck 15 2 (witnessData witness437) scaled437.toList = true :=
  Eq.refl true
private theorem marginRaw437 : marginCheck 15 (adjData adj437) scaled437.toList = true :=
  Eq.refl true
private theorem increasingRaw437 : increasing (vertices437.toList.map (vertexKey code437)) = true :=
  Eq.refl true
private theorem edgesRaw437 : ((orderedEdges code437) == edges437) = true :=
  Eq.refl true
private theorem adjRaw437 :
    ((predecessorsFrom code437 vertices437 edges437).toList == adj437.toList) = true :=
  Eq.refl true

private theorem adjChecked437 :
    (letI := codeOrder code437; indexedPredecessors code437.graph) = adj437 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code437 vertices437 increasingRaw437,
    beq_iff_eq.mp edgesRaw437]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw437)

private theorem strict437 :
    4 * codeD code437 < (Fintype.card code437.Vertex - 6) * codeC code437 :=
  MostafaFinal.strict_of_compact code437 adj437 witness437 scaled437 2
    adjChecked437.symm bfsRaw437 scoresRaw437 marginRaw437

private theorem decoded437 : decodeKey 4 [17, 289, 292, 562, 819] = some code437 := by
  have hserial : serialCode code437 = [17, 289, 292, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code437 (by decide) (by decide +kernel)

private def code438 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 5, 0, 4].get⟩
private def adj438 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 10], [2, 3], [3, 11, 14], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness438 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled438 : Vector Nat 15 := #v[0, 26, 72, 105, 64, 82, 24, 15, 16, 24, 36, 22, 2, 2, 22]
private def vertices438 : Vector code438.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code438.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code438.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code438.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code438.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code438.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code438.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code438.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code438.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code438.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code438.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code438.extra 4))⟩]
private def edges438 : List (code438.Vertex × code438.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code438.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code438.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code438.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code438.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code438.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code438.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code438.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code438.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code438.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code438.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code438.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code438.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code438.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code438.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code438.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code438.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code438.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code438.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code438.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code438.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code438.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code438.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw438 : bfsCheck 15 (adjData adj438) (witnessData witness438) = true :=
  Eq.refl true
private theorem scoresRaw438 : scoresCheck 15 2 (witnessData witness438) scaled438.toList = true :=
  Eq.refl true
private theorem marginRaw438 : marginCheck 15 (adjData adj438) scaled438.toList = true :=
  Eq.refl true
private theorem increasingRaw438 : increasing (vertices438.toList.map (vertexKey code438)) = true :=
  Eq.refl true
private theorem edgesRaw438 : ((orderedEdges code438) == edges438) = true :=
  Eq.refl true
private theorem adjRaw438 :
    ((predecessorsFrom code438 vertices438 edges438).toList == adj438.toList) = true :=
  Eq.refl true

private theorem adjChecked438 :
    (letI := codeOrder code438; indexedPredecessors code438.graph) = adj438 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code438 vertices438 increasingRaw438,
    beq_iff_eq.mp edgesRaw438]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw438)

private theorem strict438 :
    4 * codeD code438 < (Fintype.card code438.Vertex - 6) * codeC code438 :=
  MostafaFinal.strict_of_compact code438 adj438 witness438 scaled438 2
    adjChecked438.symm bfsRaw438 scoresRaw438 marginRaw438

private theorem decoded438 : decodeKey 4 [17, 289, 293, 560, 820] = some code438 := by
  have hserial : serialCode code438 = [17, 289, 293, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code438 (by decide) (by decide +kernel)

private def code439 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 5, 1, 3].get⟩
private def adj439 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 11], [2, 3], [10, 12, 14], [2, 7], [6, 8], [7, 9], [8, 11], [3, 5], [3, 9], [5, 13], [12, 14], [5, 13]]
private def witness439 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (7, 2), (8, 4), (7, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 2), (8, 4), (7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled439 : Vector Nat 15 := #v[0, 52, 144, 210, 128, 134, 48, 30, 32, 48, 160, 72, 24, 2, 24]
private def vertices439 : Vector code439.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code439.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code439.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code439.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code439.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code439.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code439.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code439.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code439.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code439.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code439.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code439.extra 4))⟩]
private def edges439 : List (code439.Vertex × code439.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code439.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code439.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code439.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code439.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code439.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code439.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code439.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code439.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code439.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code439.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code439.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code439.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code439.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code439.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code439.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code439.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code439.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code439.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code439.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code439.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code439.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code439.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw439 : bfsCheck 15 (adjData adj439) (witnessData witness439) = true :=
  Eq.refl true
private theorem scoresRaw439 : scoresCheck 15 4 (witnessData witness439) scaled439.toList = true :=
  Eq.refl true
private theorem marginRaw439 : marginCheck 15 (adjData adj439) scaled439.toList = true :=
  Eq.refl true
private theorem increasingRaw439 : increasing (vertices439.toList.map (vertexKey code439)) = true :=
  Eq.refl true
private theorem edgesRaw439 : ((orderedEdges code439) == edges439) = true :=
  Eq.refl true
private theorem adjRaw439 :
    ((predecessorsFrom code439 vertices439 edges439).toList == adj439.toList) = true :=
  Eq.refl true

private theorem adjChecked439 :
    (letI := codeOrder code439; indexedPredecessors code439.graph) = adj439 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code439 vertices439 increasingRaw439,
    beq_iff_eq.mp edgesRaw439]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw439)

private theorem strict439 :
    4 * codeD code439 < (Fintype.card code439.Vertex - 6) * codeC code439 :=
  MostafaFinal.strict_of_compact code439 adj439 witness439 scaled439 4
    adjChecked439.symm bfsRaw439 scoresRaw439 marginRaw439

private theorem decoded439 : decodeKey 4 [17, 289, 293, 561, 819] = some code439 := by
  have hserial : serialCode code439 = [17, 289, 293, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code439 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 292, 560, 821],
  [17, 289, 292, 561, 820],
  [17, 289, 292, 562, 819],
  [17, 289, 293, 560, 820],
  [17, 289, 293, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code435, code436, code437, code438, code439] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded435, decoded436, decoded437, decoded438, decoded439]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict435
  · exact strict436
  · exact strict437
  · exact strict438
  · exact strict439

end ScoreK4From0435To0440
