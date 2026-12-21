/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0080To0085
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

namespace ScoreK4From0080To0085

private def code80 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 0, 4].get⟩
private def adj80 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 8, 11], [2, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [4, 10]]
private def witness80 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled80 : Vector Nat 12 := #v[0, 10, 24, 33, 29, 3, 1, 6, 8, 1, 1, 8]
private def vertices80 : Vector code80.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code80.extra 4))⟩]
private def edges80 : List (code80.Vertex × code80.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw80 : bfsCheck 12 (adjData adj80) (witnessData witness80) = true :=
  Eq.refl true
private theorem scoresRaw80 : scoresCheck 12 1 (witnessData witness80) scaled80.toList = true :=
  Eq.refl true
private theorem marginRaw80 : marginCheck 12 (adjData adj80) scaled80.toList = true :=
  Eq.refl true
private theorem increasingRaw80 : increasing (vertices80.toList.map (vertexKey code80)) = true :=
  Eq.refl true
private theorem edgesRaw80 : ((orderedEdges code80) == edges80) = true :=
  Eq.refl true
private theorem adjRaw80 :
    ((predecessorsFrom code80 vertices80 edges80).toList == adj80.toList) = true :=
  Eq.refl true

private theorem adjChecked80 :
    (letI := codeOrder code80; indexedPredecessors code80.graph) = adj80 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code80 vertices80 increasingRaw80,
    beq_iff_eq.mp edgesRaw80]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw80)

private theorem strict80 :
    4 * codeD code80 < (Fintype.card code80.Vertex - 6) * codeC code80 :=
  MostafaFinal.strict_of_compact code80 adj80 witness80 scaled80 1
    adjChecked80.symm bfsRaw80 scoresRaw80 marginRaw80

private theorem decoded80 : decodeKey 4 [17, 288, 291, 560, 820] = some code80 := by
  have hserial : serialCode code80 = [17, 288, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code80 (by decide) (by decide +kernel)

private def code81 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 1, 3].get⟩
private def adj81 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [8, 9, 11], [2, 6], [5, 7], [3, 6], [3, 4], [4, 10], [9, 11], [4, 10]]
private def witness81 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled81 : Vector Nat 12 := #v[0, 20, 48, 66, 49, 6, 2, 12, 56, 9, 1, 9]
private def vertices81 : Vector code81.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code81.extra 4))⟩]
private def edges81 : List (code81.Vertex × code81.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code81.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code81.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw81 : bfsCheck 12 (adjData adj81) (witnessData witness81) = true :=
  Eq.refl true
private theorem scoresRaw81 : scoresCheck 12 2 (witnessData witness81) scaled81.toList = true :=
  Eq.refl true
private theorem marginRaw81 : marginCheck 12 (adjData adj81) scaled81.toList = true :=
  Eq.refl true
private theorem increasingRaw81 : increasing (vertices81.toList.map (vertexKey code81)) = true :=
  Eq.refl true
private theorem edgesRaw81 : ((orderedEdges code81) == edges81) = true :=
  Eq.refl true
private theorem adjRaw81 :
    ((predecessorsFrom code81 vertices81 edges81).toList == adj81.toList) = true :=
  Eq.refl true

private theorem adjChecked81 :
    (letI := codeOrder code81; indexedPredecessors code81.graph) = adj81 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code81 vertices81 increasingRaw81,
    beq_iff_eq.mp edgesRaw81]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw81)

private theorem strict81 :
    4 * codeD code81 < (Fintype.card code81.Vertex - 6) * codeC code81 :=
  MostafaFinal.strict_of_compact code81 adj81 witness81 scaled81 2
    adjChecked81.symm bfsRaw81 scoresRaw81 marginRaw81

private theorem decoded81 : decodeKey 4 [17, 288, 291, 561, 819] = some code81 := by
  have hserial : serialCode code81 = [17, 288, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code81 (by decide) (by decide +kernel)

private def code82 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 0, 3].get⟩
private def adj82 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 9, 11], [2, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [4, 10]]
private def witness82 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled82 : Vector Nat 12 := #v[0, 40, 104, 132, 98, 28, 12, 16, 36, 18, 2, 18]
private def vertices82 : Vector code82.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code82.extra 4))⟩]
private def edges82 : List (code82.Vertex × code82.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code82.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw82 : bfsCheck 12 (adjData adj82) (witnessData witness82) = true :=
  Eq.refl true
private theorem scoresRaw82 : scoresCheck 12 4 (witnessData witness82) scaled82.toList = true :=
  Eq.refl true
private theorem marginRaw82 : marginCheck 12 (adjData adj82) scaled82.toList = true :=
  Eq.refl true
private theorem increasingRaw82 : increasing (vertices82.toList.map (vertexKey code82)) = true :=
  Eq.refl true
private theorem edgesRaw82 : ((orderedEdges code82) == edges82) = true :=
  Eq.refl true
private theorem adjRaw82 :
    ((predecessorsFrom code82 vertices82 edges82).toList == adj82.toList) = true :=
  Eq.refl true

private theorem adjChecked82 :
    (letI := codeOrder code82; indexedPredecessors code82.graph) = adj82 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code82 vertices82 increasingRaw82,
    beq_iff_eq.mp edgesRaw82]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw82)

private theorem strict82 :
    4 * codeD code82 < (Fintype.card code82.Vertex - 6) * codeC code82 :=
  MostafaFinal.strict_of_compact code82 adj82 witness82 scaled82 4
    adjChecked82.symm bfsRaw82 scoresRaw82 marginRaw82

private theorem decoded82 : decodeKey 4 [17, 288, 292, 560, 819] = some code82 := by
  have hserial : serialCode code82 = [17, 288, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code82 (by decide) (by decide +kernel)

private def code83 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 0, 5].get⟩
private def adj83 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 6], [2, 3], [3, 7, 11], [2, 3], [5, 8], [7, 9], [8, 10], [9, 11], [5, 10]]
private def witness83 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 4), (7, 4), (6, 4), (4, 2), (5, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled83 : Vector Nat 12 := #v[0, 40, 74, 122, 42, 128, 42, 44, 20, 8, 20, 44]
private def vertices83 : Vector code83.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code83.extra 4))⟩]
private def edges83 : List (code83.Vertex × code83.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw83 : bfsCheck 12 (adjData adj83) (witnessData witness83) = true :=
  Eq.refl true
private theorem scoresRaw83 : scoresCheck 12 4 (witnessData witness83) scaled83.toList = true :=
  Eq.refl true
private theorem marginRaw83 : marginCheck 12 (adjData adj83) scaled83.toList = true :=
  Eq.refl true
private theorem increasingRaw83 : increasing (vertices83.toList.map (vertexKey code83)) = true :=
  Eq.refl true
private theorem edgesRaw83 : ((orderedEdges code83) == edges83) = true :=
  Eq.refl true
private theorem adjRaw83 :
    ((predecessorsFrom code83 vertices83 edges83).toList == adj83.toList) = true :=
  Eq.refl true

private theorem adjChecked83 :
    (letI := codeOrder code83; indexedPredecessors code83.graph) = adj83 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code83 vertices83 increasingRaw83,
    beq_iff_eq.mp edgesRaw83]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw83)

private theorem strict83 :
    4 * codeD code83 < (Fintype.card code83.Vertex - 6) * codeC code83 :=
  MostafaFinal.strict_of_compact code83 adj83 witness83 scaled83 4
    adjChecked83.symm bfsRaw83 scoresRaw83 marginRaw83

private theorem decoded83 : decodeKey 4 [17, 289, 289, 560, 821] = some code83 := by
  have hserial : serialCode code83 = [17, 289, 289, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code83 (by decide) (by decide +kernel)

private def code84 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 1, 4].get⟩
private def adj84 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [7, 8, 11], [2, 3], [3, 5], [5, 9], [8, 10], [9, 11], [5, 10]]
private def witness84 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled84 : Vector Nat 12 := #v[0, 20, 37, 61, 21, 58, 21, 60, 16, 2, 2, 16]
private def vertices84 : Vector code84.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code84.extra 4))⟩]
private def edges84 : List (code84.Vertex × code84.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw84 : bfsCheck 12 (adjData adj84) (witnessData witness84) = true :=
  Eq.refl true
private theorem scoresRaw84 : scoresCheck 12 2 (witnessData witness84) scaled84.toList = true :=
  Eq.refl true
private theorem marginRaw84 : marginCheck 12 (adjData adj84) scaled84.toList = true :=
  Eq.refl true
private theorem increasingRaw84 : increasing (vertices84.toList.map (vertexKey code84)) = true :=
  Eq.refl true
private theorem edgesRaw84 : ((orderedEdges code84) == edges84) = true :=
  Eq.refl true
private theorem adjRaw84 :
    ((predecessorsFrom code84 vertices84 edges84).toList == adj84.toList) = true :=
  Eq.refl true

private theorem adjChecked84 :
    (letI := codeOrder code84; indexedPredecessors code84.graph) = adj84 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code84 vertices84 increasingRaw84,
    beq_iff_eq.mp edgesRaw84]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw84)

private theorem strict84 :
    4 * codeD code84 < (Fintype.card code84.Vertex - 6) * codeC code84 :=
  MostafaFinal.strict_of_compact code84 adj84 witness84 scaled84 2
    adjChecked84.symm bfsRaw84 scoresRaw84 marginRaw84

private theorem decoded84 : decodeKey 4 [17, 289, 289, 561, 820] = some code84 := by
  have hserial : serialCode code84 = [17, 289, 289, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code84 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 291, 560, 820],
  [17, 288, 291, 561, 819],
  [17, 288, 292, 560, 819],
  [17, 289, 289, 560, 821],
  [17, 289, 289, 561, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code80, code81, code82, code83, code84] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded80, decoded81, decoded82, decoded83, decoded84]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict80
  · exact strict81
  · exact strict82
  · exact strict83
  · exact strict84

end ScoreK4From0080To0085
