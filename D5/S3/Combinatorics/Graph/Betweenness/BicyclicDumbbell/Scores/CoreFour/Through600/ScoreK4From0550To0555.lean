/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0550To0555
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

namespace ScoreK4From0550To0555

private def code550 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 3, 5].get⟩
private def adj550 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 8, 12], [1, 3], [2, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness550 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (6, 2), (3, 2), (4, 2), (7, 2), (8, 4), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled550 : Vector Nat 13 := #v[0, 156, 110, 148, 144, 20, 2, 20, 50, 22, 8, 22, 50]
private def vertices550 : Vector code550.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code550.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code550.extra 4))⟩]
private def edges550 : List (code550.Vertex × code550.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code550.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code550.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code550.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code550.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code550.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw550 : bfsCheck 13 (adjData adj550) (witnessData witness550) = true :=
  Eq.refl true
private theorem scoresRaw550 : scoresCheck 13 4 (witnessData witness550) scaled550.toList = true :=
  Eq.refl true
private theorem marginRaw550 : marginCheck 13 (adjData adj550) scaled550.toList = true :=
  Eq.refl true
private theorem increasingRaw550 : increasing (vertices550.toList.map (vertexKey code550)) = true :=
  Eq.refl true
private theorem edgesRaw550 : ((orderedEdges code550) == edges550) = true :=
  Eq.refl true
private theorem adjRaw550 :
    ((predecessorsFrom code550 vertices550 edges550).toList == adj550.toList) = true :=
  Eq.refl true

private theorem adjChecked550 :
    (letI := codeOrder code550; indexedPredecessors code550.graph) = adj550 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code550 vertices550 increasingRaw550,
    beq_iff_eq.mp edgesRaw550]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw550)

private theorem strict550 :
    4 * codeD code550 < (Fintype.card code550.Vertex - 6) * codeC code550 :=
  MostafaFinal.strict_of_compact code550 adj550 witness550 scaled550 4
    adjChecked550.symm bfsRaw550 scoresRaw550 marginRaw550

private theorem decoded550 : decodeKey 4 [16, 288, 305, 547, 821] = some code550 := by
  have hserial : serialCode code550 = [16, 288, 305, 547, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code550 (by decide) (by decide +kernel)

private def code551 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 4, 4].get⟩
private def adj551 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 9, 12], [1, 3], [2, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [3, 11]]
private def witness551 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled551 : Vector Nat 13 := #v[0, 41, 33, 33, 35, 9, 1, 1, 9, 9, 1, 1, 9]
private def vertices551 : Vector code551.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code551.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code551.extra 4))⟩]
private def edges551 : List (code551.Vertex × code551.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code551.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code551.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw551 : bfsCheck 13 (adjData adj551) (witnessData witness551) = true :=
  Eq.refl true
private theorem scoresRaw551 : scoresCheck 13 1 (witnessData witness551) scaled551.toList = true :=
  Eq.refl true
private theorem marginRaw551 : marginCheck 13 (adjData adj551) scaled551.toList = true :=
  Eq.refl true
private theorem increasingRaw551 : increasing (vertices551.toList.map (vertexKey code551)) = true :=
  Eq.refl true
private theorem edgesRaw551 : ((orderedEdges code551) == edges551) = true :=
  Eq.refl true
private theorem adjRaw551 :
    ((predecessorsFrom code551 vertices551 edges551).toList == adj551.toList) = true :=
  Eq.refl true

private theorem adjChecked551 :
    (letI := codeOrder code551; indexedPredecessors code551.graph) = adj551 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code551 vertices551 increasingRaw551,
    beq_iff_eq.mp edgesRaw551]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw551)

private theorem strict551 :
    4 * codeD code551 < (Fintype.card code551.Vertex - 6) * codeC code551 :=
  MostafaFinal.strict_of_compact code551 adj551 witness551 scaled551 1
    adjChecked551.symm bfsRaw551 scoresRaw551 marginRaw551

private theorem decoded551 : decodeKey 4 [16, 288, 305, 548, 820] = some code551 := by
  have hserial : serialCode code551 = [16, 288, 305, 548, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code551 (by decide) (by decide +kernel)

private def code552 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 5, 3].get⟩
private def adj552 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 9], [4, 10, 12], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [3, 11]]
private def witness552 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled552 : Vector Nat 13 := #v[0, 164, 148, 110, 128, 50, 22, 8, 22, 50, 20, 2, 20]
private def vertices552 : Vector code552.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code552.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code552.extra 4))⟩]
private def edges552 : List (code552.Vertex × code552.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code552.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code552.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code552.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code552.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code552.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw552 : bfsCheck 13 (adjData adj552) (witnessData witness552) = true :=
  Eq.refl true
private theorem scoresRaw552 : scoresCheck 13 4 (witnessData witness552) scaled552.toList = true :=
  Eq.refl true
private theorem marginRaw552 : marginCheck 13 (adjData adj552) scaled552.toList = true :=
  Eq.refl true
private theorem increasingRaw552 : increasing (vertices552.toList.map (vertexKey code552)) = true :=
  Eq.refl true
private theorem edgesRaw552 : ((orderedEdges code552) == edges552) = true :=
  Eq.refl true
private theorem adjRaw552 :
    ((predecessorsFrom code552 vertices552 edges552).toList == adj552.toList) = true :=
  Eq.refl true

private theorem adjChecked552 :
    (letI := codeOrder code552; indexedPredecessors code552.graph) = adj552 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code552 vertices552 increasingRaw552,
    beq_iff_eq.mp edgesRaw552]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw552)

private theorem strict552 :
    4 * codeD code552 < (Fintype.card code552.Vertex - 6) * codeC code552 :=
  MostafaFinal.strict_of_compact code552 adj552 witness552 scaled552 4
    adjChecked552.symm bfsRaw552 scoresRaw552 marginRaw552

private theorem decoded552 : decodeKey 4 [16, 288, 305, 549, 819] = some code552 := by
  have hserial : serialCode code552 = [16, 288, 305, 549, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code552 (by decide) (by decide +kernel)

private def code553 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 3, 4].get⟩
private def adj553 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 9, 12], [1, 5], [3, 4], [2, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [3, 11]]
private def witness553 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled553 : Vector Nat 13 := #v[0, 78, 55, 66, 72, 70, 10, 1, 10, 18, 2, 2, 18]
private def vertices553 : Vector code553.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code553.extra 4))⟩]
private def edges553 : List (code553.Vertex × code553.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code553.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code553.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code553.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code553.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code553.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw553 : bfsCheck 13 (adjData adj553) (witnessData witness553) = true :=
  Eq.refl true
private theorem scoresRaw553 : scoresCheck 13 2 (witnessData witness553) scaled553.toList = true :=
  Eq.refl true
private theorem marginRaw553 : marginCheck 13 (adjData adj553) scaled553.toList = true :=
  Eq.refl true
private theorem increasingRaw553 : increasing (vertices553.toList.map (vertexKey code553)) = true :=
  Eq.refl true
private theorem edgesRaw553 : ((orderedEdges code553) == edges553) = true :=
  Eq.refl true
private theorem adjRaw553 :
    ((predecessorsFrom code553 vertices553 edges553).toList == adj553.toList) = true :=
  Eq.refl true

private theorem adjChecked553 :
    (letI := codeOrder code553; indexedPredecessors code553.graph) = adj553 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code553 vertices553 increasingRaw553,
    beq_iff_eq.mp edgesRaw553]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw553)

private theorem strict553 :
    4 * codeD code553 < (Fintype.card code553.Vertex - 6) * codeC code553 :=
  MostafaFinal.strict_of_compact code553 adj553 witness553 scaled553 2
    adjChecked553.symm bfsRaw553 scoresRaw553 marginRaw553

private theorem decoded553 : decodeKey 4 [16, 288, 306, 547, 820] = some code553 := by
  have hserial : serialCode code553 = [16, 288, 306, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code553 (by decide) (by decide +kernel)

private def code554 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 4, 3].get⟩
private def adj554 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 9], [5, 10, 12], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [3, 11]]
private def witness554 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 2), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled554 : Vector Nat 13 := #v[0, 82, 66, 55, 70, 64, 18, 2, 2, 18, 10, 1, 10]
private def vertices554 : Vector code554.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code554.extra 4))⟩]
private def edges554 : List (code554.Vertex × code554.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code554.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code554.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code554.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code554.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code554.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw554 : bfsCheck 13 (adjData adj554) (witnessData witness554) = true :=
  Eq.refl true
private theorem scoresRaw554 : scoresCheck 13 2 (witnessData witness554) scaled554.toList = true :=
  Eq.refl true
private theorem marginRaw554 : marginCheck 13 (adjData adj554) scaled554.toList = true :=
  Eq.refl true
private theorem increasingRaw554 : increasing (vertices554.toList.map (vertexKey code554)) = true :=
  Eq.refl true
private theorem edgesRaw554 : ((orderedEdges code554) == edges554) = true :=
  Eq.refl true
private theorem adjRaw554 :
    ((predecessorsFrom code554 vertices554 edges554).toList == adj554.toList) = true :=
  Eq.refl true

private theorem adjChecked554 :
    (letI := codeOrder code554; indexedPredecessors code554.graph) = adj554 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code554 vertices554 increasingRaw554,
    beq_iff_eq.mp edgesRaw554]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw554)

private theorem strict554 :
    4 * codeD code554 < (Fintype.card code554.Vertex - 6) * codeC code554 :=
  MostafaFinal.strict_of_compact code554 adj554 witness554 scaled554 2
    adjChecked554.symm bfsRaw554 scoresRaw554 marginRaw554

private theorem decoded554 : decodeKey 4 [16, 288, 306, 548, 819] = some code554 := by
  have hserial : serialCode code554 = [16, 288, 306, 548, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code554 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 305, 547, 821],
  [16, 288, 305, 548, 820],
  [16, 288, 305, 549, 819],
  [16, 288, 306, 547, 820],
  [16, 288, 306, 548, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code550, code551, code552, code553, code554] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded550, decoded551, decoded552, decoded553, decoded554]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict550
  · exact strict551
  · exact strict552
  · exact strict553
  · exact strict554

end ScoreK4From0550To0555
