/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0250To0255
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

namespace ScoreK4From0250To0255

private def code250 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 1, 4].get⟩
private def adj250 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [9, 10, 13], [2, 6], [5, 7], [6, 8], [3, 7], [3, 4], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness250 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled250 : Vector Nat 14 := #v[0, 24, 66, 94, 74, 16, 6, 10, 24, 80, 20, 2, 2, 20]
private def vertices250 : Vector code250.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code250.extra 4))⟩]
private def edges250 : List (code250.Vertex × code250.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code250.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code250.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code250.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code250.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code250.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code250.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code250.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw250 : bfsCheck 14 (adjData adj250) (witnessData witness250) = true :=
  Eq.refl true
private theorem scoresRaw250 : scoresCheck 14 2 (witnessData witness250) scaled250.toList = true :=
  Eq.refl true
private theorem marginRaw250 : marginCheck 14 (adjData adj250) scaled250.toList = true :=
  Eq.refl true
private theorem increasingRaw250 : increasing (vertices250.toList.map (vertexKey code250)) = true :=
  Eq.refl true
private theorem edgesRaw250 : ((orderedEdges code250) == edges250) = true :=
  Eq.refl true
private theorem adjRaw250 :
    ((predecessorsFrom code250 vertices250 edges250).toList == adj250.toList) = true :=
  Eq.refl true

private theorem adjChecked250 :
    (letI := codeOrder code250; indexedPredecessors code250.graph) = adj250 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code250 vertices250 increasingRaw250,
    beq_iff_eq.mp edgesRaw250]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw250)

private theorem strict250 :
    4 * codeD code250 < (Fintype.card code250.Vertex - 6) * codeC code250 :=
  MostafaFinal.strict_of_compact code250 adj250 witness250 scaled250 2
    adjChecked250.symm bfsRaw250 scoresRaw250 marginRaw250

private theorem decoded250 : decodeKey 4 [17, 288, 292, 561, 820] = some code250 := by
  have hserial : serialCode code250 = [17, 288, 292, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code250 (by decide) (by decide +kernel)

private def code251 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 2, 3].get⟩
private def adj251 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [10, 11, 13], [2, 6], [5, 7], [6, 8], [3, 7], [3, 10], [4, 9], [4, 12], [11, 13], [4, 12]]
private def witness251 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (8, 4), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled251 : Vector Nat 14 := #v[0, 48, 132, 188, 122, 32, 12, 20, 48, 160, 144, 22, 2, 22]
private def vertices251 : Vector code251.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code251.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code251.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code251.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code251.extra 4))⟩]
private def edges251 : List (code251.Vertex × code251.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code251.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code251.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code251.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code251.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code251.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code251.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code251.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code251.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code251.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code251.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code251.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw251 : bfsCheck 14 (adjData adj251) (witnessData witness251) = true :=
  Eq.refl true
private theorem scoresRaw251 : scoresCheck 14 4 (witnessData witness251) scaled251.toList = true :=
  Eq.refl true
private theorem marginRaw251 : marginCheck 14 (adjData adj251) scaled251.toList = true :=
  Eq.refl true
private theorem increasingRaw251 : increasing (vertices251.toList.map (vertexKey code251)) = true :=
  Eq.refl true
private theorem edgesRaw251 : ((orderedEdges code251) == edges251) = true :=
  Eq.refl true
private theorem adjRaw251 :
    ((predecessorsFrom code251 vertices251 edges251).toList == adj251.toList) = true :=
  Eq.refl true

private theorem adjChecked251 :
    (letI := codeOrder code251; indexedPredecessors code251.graph) = adj251 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code251 vertices251 increasingRaw251,
    beq_iff_eq.mp edgesRaw251]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw251)

private theorem strict251 :
    4 * codeD code251 < (Fintype.card code251.Vertex - 6) * codeC code251 :=
  MostafaFinal.strict_of_compact code251 adj251 witness251 scaled251 4
    adjChecked251.symm bfsRaw251 scoresRaw251 marginRaw251

private theorem decoded251 : decodeKey 4 [17, 288, 292, 562, 819] = some code251 := by
  have hserial : serialCode code251 = [17, 288, 292, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code251 (by decide) (by decide +kernel)

private def code252 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 5, 0, 4].get⟩
private def adj252 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 10, 13], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness252 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled252 : Vector Nat 14 := #v[0, 12, 35, 47, 37, 12, 5, 3, 8, 15, 10, 1, 1, 10]
private def vertices252 : Vector code252.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code252.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code252.extra 4))⟩]
private def edges252 : List (code252.Vertex × code252.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code252.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code252.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code252.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code252.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code252.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code252.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw252 : bfsCheck 14 (adjData adj252) (witnessData witness252) = true :=
  Eq.refl true
private theorem scoresRaw252 : scoresCheck 14 1 (witnessData witness252) scaled252.toList = true :=
  Eq.refl true
private theorem marginRaw252 : marginCheck 14 (adjData adj252) scaled252.toList = true :=
  Eq.refl true
private theorem increasingRaw252 : increasing (vertices252.toList.map (vertexKey code252)) = true :=
  Eq.refl true
private theorem edgesRaw252 : ((orderedEdges code252) == edges252) = true :=
  Eq.refl true
private theorem adjRaw252 :
    ((predecessorsFrom code252 vertices252 edges252).toList == adj252.toList) = true :=
  Eq.refl true

private theorem adjChecked252 :
    (letI := codeOrder code252; indexedPredecessors code252.graph) = adj252 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code252 vertices252 increasingRaw252,
    beq_iff_eq.mp edgesRaw252]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw252)

private theorem strict252 :
    4 * codeD code252 < (Fintype.card code252.Vertex - 6) * codeC code252 :=
  MostafaFinal.strict_of_compact code252 adj252 witness252 scaled252 1
    adjChecked252.symm bfsRaw252 scoresRaw252 marginRaw252

private theorem decoded252 : decodeKey 4 [17, 288, 293, 560, 820] = some code252 := by
  have hserial : serialCode code252 = [17, 288, 293, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code252 (by decide) (by decide +kernel)

private def code253 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 5, 1, 3].get⟩
private def adj253 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 10], [9, 11, 13], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [3, 8], [4, 12], [11, 13], [4, 12]]
private def witness253 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 2), (7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled253 : Vector Nat 14 := #v[0, 24, 70, 94, 61, 24, 10, 6, 16, 72, 30, 11, 1, 11]
private def vertices253 : Vector code253.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code253.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code253.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code253.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code253.extra 4))⟩]
private def edges253 : List (code253.Vertex × code253.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code253.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code253.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code253.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code253.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code253.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code253.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code253.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code253.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw253 : bfsCheck 14 (adjData adj253) (witnessData witness253) = true :=
  Eq.refl true
private theorem scoresRaw253 : scoresCheck 14 2 (witnessData witness253) scaled253.toList = true :=
  Eq.refl true
private theorem marginRaw253 : marginCheck 14 (adjData adj253) scaled253.toList = true :=
  Eq.refl true
private theorem increasingRaw253 : increasing (vertices253.toList.map (vertexKey code253)) = true :=
  Eq.refl true
private theorem edgesRaw253 : ((orderedEdges code253) == edges253) = true :=
  Eq.refl true
private theorem adjRaw253 :
    ((predecessorsFrom code253 vertices253 edges253).toList == adj253.toList) = true :=
  Eq.refl true

private theorem adjChecked253 :
    (letI := codeOrder code253; indexedPredecessors code253.graph) = adj253 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code253 vertices253 increasingRaw253,
    beq_iff_eq.mp edgesRaw253]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw253)

private theorem strict253 :
    4 * codeD code253 < (Fintype.card code253.Vertex - 6) * codeC code253 :=
  MostafaFinal.strict_of_compact code253 adj253 witness253 scaled253 2
    adjChecked253.symm bfsRaw253 scoresRaw253 marginRaw253

private theorem decoded253 : decodeKey 4 [17, 288, 293, 561, 819] = some code253 := by
  have hserial : serialCode code253 = [17, 288, 293, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code253 (by decide) (by decide +kernel)

private def code254 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 6, 0, 3].get⟩
private def adj254 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 13], [3, 10, 12], [2, 6], [5, 7], [6, 8], [7, 9], [8, 13], [4, 11], [10, 12], [4, 11], [3, 9]]
private def witness254 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 4), (6, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]
private def scaled254 : Vector Nat 14 := #v[0, 48, 146, 182, 122, 62, 38, 22, 26, 46, 22, 2, 22, 70]
private def vertices254 : Vector code254.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code254.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code254.extra 2))⟩]
private def edges254 : List (code254.Vertex × code254.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code254.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code254.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code254.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code254.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code254.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw254 : bfsCheck 14 (adjData adj254) (witnessData witness254) = true :=
  Eq.refl true
private theorem scoresRaw254 : scoresCheck 14 4 (witnessData witness254) scaled254.toList = true :=
  Eq.refl true
private theorem marginRaw254 : marginCheck 14 (adjData adj254) scaled254.toList = true :=
  Eq.refl true
private theorem increasingRaw254 : increasing (vertices254.toList.map (vertexKey code254)) = true :=
  Eq.refl true
private theorem edgesRaw254 : ((orderedEdges code254) == edges254) = true :=
  Eq.refl true
private theorem adjRaw254 :
    ((predecessorsFrom code254 vertices254 edges254).toList == adj254.toList) = true :=
  Eq.refl true

private theorem adjChecked254 :
    (letI := codeOrder code254; indexedPredecessors code254.graph) = adj254 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code254 vertices254 increasingRaw254,
    beq_iff_eq.mp edgesRaw254]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw254)

private theorem strict254 :
    4 * codeD code254 < (Fintype.card code254.Vertex - 6) * codeC code254 :=
  MostafaFinal.strict_of_compact code254 adj254 witness254 scaled254 4
    adjChecked254.symm bfsRaw254 scoresRaw254 marginRaw254

private theorem decoded254 : decodeKey 4 [17, 288, 294, 560, 819] = some code254 := by
  have hserial : serialCode code254 = [17, 288, 294, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code254 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 292, 561, 820],
  [17, 288, 292, 562, 819],
  [17, 288, 293, 560, 820],
  [17, 288, 293, 561, 819],
  [17, 288, 294, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code250, code251, code252, code253, code254] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded250, decoded251, decoded252, decoded253, decoded254]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict250
  · exact strict251
  · exact strict252
  · exact strict253
  · exact strict254

end ScoreK4From0250To0255
