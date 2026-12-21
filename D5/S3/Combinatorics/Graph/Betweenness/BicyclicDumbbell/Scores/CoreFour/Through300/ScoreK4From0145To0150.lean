/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0145To0150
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

namespace ScoreK4From0145To0150

private def code145 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 0, 5].get⟩
private def adj145 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 8, 12], [2, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness145 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled145 : Vector Nat 13 := #v[0, 22, 54, 78, 74, 6, 2, 14, 25, 11, 4, 11, 25]
private def vertices145 : Vector code145.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code145.extra 4))⟩]
private def edges145 : List (code145.Vertex × code145.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code145.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw145 : bfsCheck 13 (adjData adj145) (witnessData witness145) = true :=
  Eq.refl true
private theorem scoresRaw145 : scoresCheck 13 2 (witnessData witness145) scaled145.toList = true :=
  Eq.refl true
private theorem marginRaw145 : marginCheck 13 (adjData adj145) scaled145.toList = true :=
  Eq.refl true
private theorem increasingRaw145 : increasing (vertices145.toList.map (vertexKey code145)) = true :=
  Eq.refl true
private theorem edgesRaw145 : ((orderedEdges code145) == edges145) = true :=
  Eq.refl true
private theorem adjRaw145 :
    ((predecessorsFrom code145 vertices145 edges145).toList == adj145.toList) = true :=
  Eq.refl true

private theorem adjChecked145 :
    (letI := codeOrder code145; indexedPredecessors code145.graph) = adj145 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code145 vertices145 increasingRaw145,
    beq_iff_eq.mp edgesRaw145]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw145)

private theorem strict145 :
    4 * codeD code145 < (Fintype.card code145.Vertex - 6) * codeC code145 :=
  MostafaFinal.strict_of_compact code145 adj145 witness145 scaled145 2
    adjChecked145.symm bfsRaw145 scoresRaw145 marginRaw145

private theorem decoded145 : decodeKey 4 [17, 288, 291, 560, 821] = some code145 := by
  have hserial : serialCode code145 = [17, 288, 291, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code145 (by decide) (by decide +kernel)

private def code146 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 1, 4].get⟩
private def adj146 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [8, 9, 12], [2, 6], [5, 7], [3, 6], [3, 4], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness146 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled146 : Vector Nat 13 := #v[0, 11, 27, 39, 33, 3, 1, 7, 35, 9, 1, 1, 9]
private def vertices146 : Vector code146.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code146.extra 4))⟩]
private def edges146 : List (code146.Vertex × code146.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw146 : bfsCheck 13 (adjData adj146) (witnessData witness146) = true :=
  Eq.refl true
private theorem scoresRaw146 : scoresCheck 13 1 (witnessData witness146) scaled146.toList = true :=
  Eq.refl true
private theorem marginRaw146 : marginCheck 13 (adjData adj146) scaled146.toList = true :=
  Eq.refl true
private theorem increasingRaw146 : increasing (vertices146.toList.map (vertexKey code146)) = true :=
  Eq.refl true
private theorem edgesRaw146 : ((orderedEdges code146) == edges146) = true :=
  Eq.refl true
private theorem adjRaw146 :
    ((predecessorsFrom code146 vertices146 edges146).toList == adj146.toList) = true :=
  Eq.refl true

private theorem adjChecked146 :
    (letI := codeOrder code146; indexedPredecessors code146.graph) = adj146 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code146 vertices146 increasingRaw146,
    beq_iff_eq.mp edgesRaw146]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw146)

private theorem strict146 :
    4 * codeD code146 < (Fintype.card code146.Vertex - 6) * codeC code146 :=
  MostafaFinal.strict_of_compact code146 adj146 witness146 scaled146 1
    adjChecked146.symm bfsRaw146 scoresRaw146 marginRaw146

private theorem decoded146 : decodeKey 4 [17, 288, 291, 561, 820] = some code146 := by
  have hserial : serialCode code146 = [17, 288, 291, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code146 (by decide) (by decide +kernel)

private def code147 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 2, 3].get⟩
private def adj147 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [9, 10, 12], [2, 6], [5, 7], [3, 6], [3, 9], [4, 8], [4, 11], [10, 12], [4, 11]]
private def witness147 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled147 : Vector Nat 13 := #v[0, 22, 54, 78, 55, 6, 2, 14, 70, 64, 10, 1, 10]
private def vertices147 : Vector code147.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code147.extra 4))⟩]
private def edges147 : List (code147.Vertex × code147.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code147.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code147.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code147.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code147.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code147.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw147 : bfsCheck 13 (adjData adj147) (witnessData witness147) = true :=
  Eq.refl true
private theorem scoresRaw147 : scoresCheck 13 2 (witnessData witness147) scaled147.toList = true :=
  Eq.refl true
private theorem marginRaw147 : marginCheck 13 (adjData adj147) scaled147.toList = true :=
  Eq.refl true
private theorem increasingRaw147 : increasing (vertices147.toList.map (vertexKey code147)) = true :=
  Eq.refl true
private theorem edgesRaw147 : ((orderedEdges code147) == edges147) = true :=
  Eq.refl true
private theorem adjRaw147 :
    ((predecessorsFrom code147 vertices147 edges147).toList == adj147.toList) = true :=
  Eq.refl true

private theorem adjChecked147 :
    (letI := codeOrder code147; indexedPredecessors code147.graph) = adj147 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code147 vertices147 increasingRaw147,
    beq_iff_eq.mp edgesRaw147]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw147)

private theorem strict147 :
    4 * codeD code147 < (Fintype.card code147.Vertex - 6) * codeC code147 :=
  MostafaFinal.strict_of_compact code147 adj147 witness147 scaled147 2
    adjChecked147.symm bfsRaw147 scoresRaw147 marginRaw147

private theorem decoded147 : decodeKey 4 [17, 288, 291, 562, 819] = some code147 := by
  have hserial : serialCode code147 = [17, 288, 291, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code147 (by decide) (by decide +kernel)

private def code148 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 0, 4].get⟩
private def adj148 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 9, 12], [2, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness148 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled148 : Vector Nat 13 := #v[0, 22, 59, 80, 66, 15, 6, 9, 21, 18, 2, 2, 18]
private def vertices148 : Vector code148.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code148.extra 4))⟩]
private def edges148 : List (code148.Vertex × code148.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw148 : bfsCheck 13 (adjData adj148) (witnessData witness148) = true :=
  Eq.refl true
private theorem scoresRaw148 : scoresCheck 13 2 (witnessData witness148) scaled148.toList = true :=
  Eq.refl true
private theorem marginRaw148 : marginCheck 13 (adjData adj148) scaled148.toList = true :=
  Eq.refl true
private theorem increasingRaw148 : increasing (vertices148.toList.map (vertexKey code148)) = true :=
  Eq.refl true
private theorem edgesRaw148 : ((orderedEdges code148) == edges148) = true :=
  Eq.refl true
private theorem adjRaw148 :
    ((predecessorsFrom code148 vertices148 edges148).toList == adj148.toList) = true :=
  Eq.refl true

private theorem adjChecked148 :
    (letI := codeOrder code148; indexedPredecessors code148.graph) = adj148 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code148 vertices148 increasingRaw148,
    beq_iff_eq.mp edgesRaw148]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw148)

private theorem strict148 :
    4 * codeD code148 < (Fintype.card code148.Vertex - 6) * codeC code148 :=
  MostafaFinal.strict_of_compact code148 adj148 witness148 scaled148 2
    adjChecked148.symm bfsRaw148 scoresRaw148 marginRaw148

private theorem decoded148 : decodeKey 4 [17, 288, 292, 560, 820] = some code148 := by
  have hserial : serialCode code148 = [17, 288, 292, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code148 (by decide) (by decide +kernel)

private def code149 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 1, 3].get⟩
private def adj149 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [9, 10, 12], [2, 6], [5, 7], [6, 8], [3, 7], [3, 4], [4, 11], [10, 12], [4, 11]]
private def witness149 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled149 : Vector Nat 13 := #v[0, 44, 118, 160, 110, 30, 12, 18, 42, 128, 20, 2, 20]
private def vertices149 : Vector code149.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code149.extra 4))⟩]
private def edges149 : List (code149.Vertex × code149.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code149.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code149.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code149.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw149 : bfsCheck 13 (adjData adj149) (witnessData witness149) = true :=
  Eq.refl true
private theorem scoresRaw149 : scoresCheck 13 4 (witnessData witness149) scaled149.toList = true :=
  Eq.refl true
private theorem marginRaw149 : marginCheck 13 (adjData adj149) scaled149.toList = true :=
  Eq.refl true
private theorem increasingRaw149 : increasing (vertices149.toList.map (vertexKey code149)) = true :=
  Eq.refl true
private theorem edgesRaw149 : ((orderedEdges code149) == edges149) = true :=
  Eq.refl true
private theorem adjRaw149 :
    ((predecessorsFrom code149 vertices149 edges149).toList == adj149.toList) = true :=
  Eq.refl true

private theorem adjChecked149 :
    (letI := codeOrder code149; indexedPredecessors code149.graph) = adj149 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code149 vertices149 increasingRaw149,
    beq_iff_eq.mp edgesRaw149]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw149)

private theorem strict149 :
    4 * codeD code149 < (Fintype.card code149.Vertex - 6) * codeC code149 :=
  MostafaFinal.strict_of_compact code149 adj149 witness149 scaled149 4
    adjChecked149.symm bfsRaw149 scoresRaw149 marginRaw149

private theorem decoded149 : decodeKey 4 [17, 288, 292, 561, 819] = some code149 := by
  have hserial : serialCode code149 = [17, 288, 292, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code149 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 291, 560, 821],
  [17, 288, 291, 561, 820],
  [17, 288, 291, 562, 819],
  [17, 288, 292, 560, 820],
  [17, 288, 292, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code145, code146, code147, code148, code149] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded145, decoded146, decoded147, decoded148, decoded149]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict145
  · exact strict146
  · exact strict147
  · exact strict148
  · exact strict149

end ScoreK4From0145To0150
