/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0540To0545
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

namespace ScoreK4From0540To0545

private def code540 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 4, 4].get⟩
private def adj540 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 8, 11], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [3, 10]]
private def witness540 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled540 : Vector Nat 12 := #v[0, 35, 29, 29, 8, 1, 1, 8, 8, 1, 1, 8]
private def vertices540 : Vector code540.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code540.extra 4))⟩]
private def edges540 : List (code540.Vertex × code540.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code540.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code540.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code540.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code540.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code540.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code540.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code540.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code540.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw540 : bfsCheck 12 (adjData adj540) (witnessData witness540) = true :=
  Eq.refl true
private theorem scoresRaw540 : scoresCheck 12 1 (witnessData witness540) scaled540.toList = true :=
  Eq.refl true
private theorem marginRaw540 : marginCheck 12 (adjData adj540) scaled540.toList = true :=
  Eq.refl true
private theorem increasingRaw540 : increasing (vertices540.toList.map (vertexKey code540)) = true :=
  Eq.refl true
private theorem edgesRaw540 : ((orderedEdges code540) == edges540) = true :=
  Eq.refl true
private theorem adjRaw540 :
    ((predecessorsFrom code540 vertices540 edges540).toList == adj540.toList) = true :=
  Eq.refl true

private theorem adjChecked540 :
    (letI := codeOrder code540; indexedPredecessors code540.graph) = adj540 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code540 vertices540 increasingRaw540,
    beq_iff_eq.mp edgesRaw540]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw540)

private theorem strict540 :
    4 * codeD code540 < (Fintype.card code540.Vertex - 6) * codeC code540 :=
  MostafaFinal.strict_of_compact code540 adj540 witness540 scaled540 1
    adjChecked540.symm bfsRaw540 scoresRaw540 marginRaw540

private theorem decoded540 : decodeKey 4 [16, 288, 304, 548, 820] = some code540 := by
  have hserial : serialCode code540 = [16, 288, 304, 548, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code540 (by decide) (by decide +kernel)

private def code541 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 3, 4].get⟩
private def adj541 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 8, 11], [1, 3], [2, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [3, 10]]
private def witness541 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled541 : Vector Nat 12 := #v[0, 68, 49, 58, 60, 9, 1, 9, 16, 2, 2, 16]
private def vertices541 : Vector code541.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code541.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code541.extra 4))⟩]
private def edges541 : List (code541.Vertex × code541.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code541.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code541.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code541.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code541.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code541.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code541.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code541.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code541.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code541.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw541 : bfsCheck 12 (adjData adj541) (witnessData witness541) = true :=
  Eq.refl true
private theorem scoresRaw541 : scoresCheck 12 2 (witnessData witness541) scaled541.toList = true :=
  Eq.refl true
private theorem marginRaw541 : marginCheck 12 (adjData adj541) scaled541.toList = true :=
  Eq.refl true
private theorem increasingRaw541 : increasing (vertices541.toList.map (vertexKey code541)) = true :=
  Eq.refl true
private theorem edgesRaw541 : ((orderedEdges code541) == edges541) = true :=
  Eq.refl true
private theorem adjRaw541 :
    ((predecessorsFrom code541 vertices541 edges541).toList == adj541.toList) = true :=
  Eq.refl true

private theorem adjChecked541 :
    (letI := codeOrder code541; indexedPredecessors code541.graph) = adj541 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code541 vertices541 increasingRaw541,
    beq_iff_eq.mp edgesRaw541]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw541)

private theorem strict541 :
    4 * codeD code541 < (Fintype.card code541.Vertex - 6) * codeC code541 :=
  MostafaFinal.strict_of_compact code541 adj541 witness541 scaled541 2
    adjChecked541.symm bfsRaw541 scoresRaw541 marginRaw541

private theorem decoded541 : decodeKey 4 [16, 288, 305, 547, 820] = some code541 := by
  have hserial : serialCode code541 = [16, 288, 305, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code541 (by decide) (by decide +kernel)

private def code542 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 4, 3].get⟩
private def adj542 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 9, 11], [1, 3], [2, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [3, 10]]
private def witness542 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled542 : Vector Nat 12 := #v[0, 70, 58, 49, 56, 16, 2, 2, 16, 9, 1, 9]
private def vertices542 : Vector code542.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code542.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code542.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code542.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code542.extra 4))⟩]
private def edges542 : List (code542.Vertex × code542.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code542.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code542.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code542.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code542.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code542.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code542.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code542.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code542.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code542.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code542.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code542.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code542.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw542 : bfsCheck 12 (adjData adj542) (witnessData witness542) = true :=
  Eq.refl true
private theorem scoresRaw542 : scoresCheck 12 2 (witnessData witness542) scaled542.toList = true :=
  Eq.refl true
private theorem marginRaw542 : marginCheck 12 (adjData adj542) scaled542.toList = true :=
  Eq.refl true
private theorem increasingRaw542 : increasing (vertices542.toList.map (vertexKey code542)) = true :=
  Eq.refl true
private theorem edgesRaw542 : ((orderedEdges code542) == edges542) = true :=
  Eq.refl true
private theorem adjRaw542 :
    ((predecessorsFrom code542 vertices542 edges542).toList == adj542.toList) = true :=
  Eq.refl true

private theorem adjChecked542 :
    (letI := codeOrder code542; indexedPredecessors code542.graph) = adj542 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code542 vertices542 increasingRaw542,
    beq_iff_eq.mp edgesRaw542]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw542)

private theorem strict542 :
    4 * codeD code542 < (Fintype.card code542.Vertex - 6) * codeC code542 :=
  MostafaFinal.strict_of_compact code542 adj542 witness542 scaled542 2
    adjChecked542.symm bfsRaw542 scoresRaw542 marginRaw542

private theorem decoded542 : decodeKey 4 [16, 288, 305, 548, 819] = some code542 := by
  have hserial : serialCode code542 = [16, 288, 305, 548, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code542 (by decide) (by decide +kernel)

private def code543 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 3, 3].get⟩
private def adj543 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 9, 11], [1, 5], [3, 4], [2, 7], [6, 8], [2, 7], [3, 10], [9, 11], [3, 10]]
private def witness543 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled543 : Vector Nat 12 := #v[0, 136, 98, 98, 120, 112, 18, 2, 18, 18, 2, 18]
private def vertices543 : Vector code543.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code543.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code543.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code543.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code543.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code543.extra 4))⟩]
private def edges543 : List (code543.Vertex × code543.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code543.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code543.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code543.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code543.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code543.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code543.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code543.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code543.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code543.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code543.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code543.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code543.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code543.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw543 : bfsCheck 12 (adjData adj543) (witnessData witness543) = true :=
  Eq.refl true
private theorem scoresRaw543 : scoresCheck 12 4 (witnessData witness543) scaled543.toList = true :=
  Eq.refl true
private theorem marginRaw543 : marginCheck 12 (adjData adj543) scaled543.toList = true :=
  Eq.refl true
private theorem increasingRaw543 : increasing (vertices543.toList.map (vertexKey code543)) = true :=
  Eq.refl true
private theorem edgesRaw543 : ((orderedEdges code543) == edges543) = true :=
  Eq.refl true
private theorem adjRaw543 :
    ((predecessorsFrom code543 vertices543 edges543).toList == adj543.toList) = true :=
  Eq.refl true

private theorem adjChecked543 :
    (letI := codeOrder code543; indexedPredecessors code543.graph) = adj543 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code543 vertices543 increasingRaw543,
    beq_iff_eq.mp edgesRaw543]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw543)

private theorem strict543 :
    4 * codeD code543 < (Fintype.card code543.Vertex - 6) * codeC code543 :=
  MostafaFinal.strict_of_compact code543 adj543 witness543 scaled543 4
    adjChecked543.symm bfsRaw543 scoresRaw543 marginRaw543

private theorem decoded543 : decodeKey 4 [16, 288, 306, 547, 819] = some code543 := by
  have hserial : serialCode code543 = [16, 288, 306, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code543 (by decide) (by decide +kernel)

private def code544 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 1, 3, 3].get⟩
private def adj544 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 9, 11], [1, 4], [2, 7], [6, 8], [2, 7], [4, 10], [9, 11], [4, 10]]
private def witness544 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (6, 2), (5, 2), (2, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled544 : Vector Nat 12 := #v[0, 140, 98, 112, 98, 112, 18, 2, 18, 18, 2, 18]
private def vertices544 : Vector code544.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code544.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code544.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code544.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code544.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code544.extra 4))⟩]
private def edges544 : List (code544.Vertex × code544.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code544.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code544.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code544.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code544.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code544.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code544.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code544.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code544.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code544.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code544.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code544.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code544.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code544.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw544 : bfsCheck 12 (adjData adj544) (witnessData witness544) = true :=
  Eq.refl true
private theorem scoresRaw544 : scoresCheck 12 4 (witnessData witness544) scaled544.toList = true :=
  Eq.refl true
private theorem marginRaw544 : marginCheck 12 (adjData adj544) scaled544.toList = true :=
  Eq.refl true
private theorem increasingRaw544 : increasing (vertices544.toList.map (vertexKey code544)) = true :=
  Eq.refl true
private theorem edgesRaw544 : ((orderedEdges code544) == edges544) = true :=
  Eq.refl true
private theorem adjRaw544 :
    ((predecessorsFrom code544 vertices544 edges544).toList == adj544.toList) = true :=
  Eq.refl true

private theorem adjChecked544 :
    (letI := codeOrder code544; indexedPredecessors code544.graph) = adj544 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code544 vertices544 increasingRaw544,
    beq_iff_eq.mp edgesRaw544]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw544)

private theorem strict544 :
    4 * codeD code544 < (Fintype.card code544.Vertex - 6) * codeC code544 :=
  MostafaFinal.strict_of_compact code544 adj544 witness544 scaled544 4
    adjChecked544.symm bfsRaw544 scoresRaw544 marginRaw544

private theorem decoded544 : decodeKey 4 [16, 289, 305, 547, 819] = some code544 := by
  have hserial : serialCode code544 = [16, 289, 305, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code544 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 304, 548, 820],
  [16, 288, 305, 547, 820],
  [16, 288, 305, 548, 819],
  [16, 288, 306, 547, 819],
  [16, 289, 305, 547, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code540, code541, code542, code543, code544] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded540, decoded541, decoded542, decoded543, decoded544]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict540
  · exact strict541
  · exact strict542
  · exact strict543
  · exact strict544

end ScoreK4From0540To0545
