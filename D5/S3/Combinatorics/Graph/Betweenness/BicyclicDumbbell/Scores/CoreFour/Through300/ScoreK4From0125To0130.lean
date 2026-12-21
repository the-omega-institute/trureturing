/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0125To0130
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

namespace ScoreK4From0125To0130

private def code125 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 1, 5].get⟩
private def adj125 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [7, 8, 12], [1, 6], [2, 5], [2, 4], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness125 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled125 : Vector Nat 13 := #v[0, 24, 72, 32, 74, 4, 16, 72, 25, 11, 4, 11, 25]
private def vertices125 : Vector code125.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code125.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code125.extra 4))⟩]
private def edges125 : List (code125.Vertex × code125.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code125.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code125.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code125.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw125 : bfsCheck 13 (adjData adj125) (witnessData witness125) = true :=
  Eq.refl true
private theorem scoresRaw125 : scoresCheck 13 2 (witnessData witness125) scaled125.toList = true :=
  Eq.refl true
private theorem marginRaw125 : marginCheck 13 (adjData adj125) scaled125.toList = true :=
  Eq.refl true
private theorem increasingRaw125 : increasing (vertices125.toList.map (vertexKey code125)) = true :=
  Eq.refl true
private theorem edgesRaw125 : ((orderedEdges code125) == edges125) = true :=
  Eq.refl true
private theorem adjRaw125 :
    ((predecessorsFrom code125 vertices125 edges125).toList == adj125.toList) = true :=
  Eq.refl true

private theorem adjChecked125 :
    (letI := codeOrder code125; indexedPredecessors code125.graph) = adj125 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code125 vertices125 increasingRaw125,
    beq_iff_eq.mp edgesRaw125]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw125)

private theorem strict125 :
    4 * codeD code125 < (Fintype.card code125.Vertex - 6) * codeC code125 :=
  MostafaFinal.strict_of_compact code125 adj125 witness125 scaled125 2
    adjChecked125.symm bfsRaw125 scoresRaw125 marginRaw125

private theorem decoded125 : decodeKey 4 [16, 289, 290, 561, 821] = some code125 := by
  have hserial : serialCode code125 = [16, 289, 290, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code125 (by decide) (by decide +kernel)

private def code126 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 2, 4].get⟩
private def adj126 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [8, 9, 12], [1, 6], [2, 5], [2, 8], [4, 7], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness126 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled126 : Vector Nat 13 := #v[0, 12, 36, 16, 33, 2, 8, 36, 35, 9, 1, 1, 9]
private def vertices126 : Vector code126.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code126.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code126.extra 4))⟩]
private def edges126 : List (code126.Vertex × code126.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code126.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code126.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code126.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw126 : bfsCheck 13 (adjData adj126) (witnessData witness126) = true :=
  Eq.refl true
private theorem scoresRaw126 : scoresCheck 13 1 (witnessData witness126) scaled126.toList = true :=
  Eq.refl true
private theorem marginRaw126 : marginCheck 13 (adjData adj126) scaled126.toList = true :=
  Eq.refl true
private theorem increasingRaw126 : increasing (vertices126.toList.map (vertexKey code126)) = true :=
  Eq.refl true
private theorem edgesRaw126 : ((orderedEdges code126) == edges126) = true :=
  Eq.refl true
private theorem adjRaw126 :
    ((predecessorsFrom code126 vertices126 edges126).toList == adj126.toList) = true :=
  Eq.refl true

private theorem adjChecked126 :
    (letI := codeOrder code126; indexedPredecessors code126.graph) = adj126 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code126 vertices126 increasingRaw126,
    beq_iff_eq.mp edgesRaw126]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw126)

private theorem strict126 :
    4 * codeD code126 < (Fintype.card code126.Vertex - 6) * codeC code126 :=
  MostafaFinal.strict_of_compact code126 adj126 witness126 scaled126 1
    adjChecked126.symm bfsRaw126 scoresRaw126 marginRaw126

private theorem decoded126 : decodeKey 4 [16, 289, 290, 562, 820] = some code126 := by
  have hserial : serialCode code126 = [16, 289, 290, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code126 (by decide) (by decide +kernel)

private def code127 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 3, 3].get⟩
private def adj127 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [9, 10, 12], [1, 6], [2, 5], [2, 8], [7, 9], [4, 8], [4, 11], [10, 12], [4, 11]]
private def witness127 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (2, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled127 : Vector Nat 13 := #v[0, 24, 72, 32, 55, 4, 16, 72, 70, 64, 10, 1, 10]
private def vertices127 : Vector code127.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code127.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code127.extra 4))⟩]
private def edges127 : List (code127.Vertex × code127.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code127.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code127.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code127.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code127.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code127.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw127 : bfsCheck 13 (adjData adj127) (witnessData witness127) = true :=
  Eq.refl true
private theorem scoresRaw127 : scoresCheck 13 2 (witnessData witness127) scaled127.toList = true :=
  Eq.refl true
private theorem marginRaw127 : marginCheck 13 (adjData adj127) scaled127.toList = true :=
  Eq.refl true
private theorem increasingRaw127 : increasing (vertices127.toList.map (vertexKey code127)) = true :=
  Eq.refl true
private theorem edgesRaw127 : ((orderedEdges code127) == edges127) = true :=
  Eq.refl true
private theorem adjRaw127 :
    ((predecessorsFrom code127 vertices127 edges127).toList == adj127.toList) = true :=
  Eq.refl true

private theorem adjChecked127 :
    (letI := codeOrder code127; indexedPredecessors code127.graph) = adj127 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code127 vertices127 increasingRaw127,
    beq_iff_eq.mp edgesRaw127]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw127)

private theorem strict127 :
    4 * codeD code127 < (Fintype.card code127.Vertex - 6) * codeC code127 :=
  MostafaFinal.strict_of_compact code127 adj127 witness127 scaled127 2
    adjChecked127.symm bfsRaw127 scoresRaw127 marginRaw127

private theorem decoded127 : decodeKey 4 [16, 289, 290, 563, 819] = some code127 := by
  have hserial : serialCode code127 = [16, 289, 290, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code127 (by decide) (by decide +kernel)

private def code128 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 0, 5].get⟩
private def adj128 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 8, 12], [1, 6], [5, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness128 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled128 : Vector Nat 13 := #v[0, 64, 154, 74, 148, 14, 22, 44, 50, 22, 8, 22, 50]
private def vertices128 : Vector code128.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code128.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code128.extra 4))⟩]
private def edges128 : List (code128.Vertex × code128.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code128.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code128.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw128 : bfsCheck 13 (adjData adj128) (witnessData witness128) = true :=
  Eq.refl true
private theorem scoresRaw128 : scoresCheck 13 4 (witnessData witness128) scaled128.toList = true :=
  Eq.refl true
private theorem marginRaw128 : marginCheck 13 (adjData adj128) scaled128.toList = true :=
  Eq.refl true
private theorem increasingRaw128 : increasing (vertices128.toList.map (vertexKey code128)) = true :=
  Eq.refl true
private theorem edgesRaw128 : ((orderedEdges code128) == edges128) = true :=
  Eq.refl true
private theorem adjRaw128 :
    ((predecessorsFrom code128 vertices128 edges128).toList == adj128.toList) = true :=
  Eq.refl true

private theorem adjChecked128 :
    (letI := codeOrder code128; indexedPredecessors code128.graph) = adj128 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code128 vertices128 increasingRaw128,
    beq_iff_eq.mp edgesRaw128]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw128)

private theorem strict128 :
    4 * codeD code128 < (Fintype.card code128.Vertex - 6) * codeC code128 :=
  MostafaFinal.strict_of_compact code128 adj128 witness128 scaled128 4
    adjChecked128.symm bfsRaw128 scoresRaw128 marginRaw128

private theorem decoded128 : decodeKey 4 [16, 289, 291, 560, 821] = some code128 := by
  have hserial : serialCode code128 = [16, 289, 291, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code128 (by decide) (by decide +kernel)

private def code129 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 1, 4].get⟩
private def adj129 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [8, 9, 12], [1, 6], [5, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness129 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled129 : Vector Nat 13 := #v[0, 32, 77, 37, 66, 7, 11, 22, 70, 18, 2, 2, 18]
private def vertices129 : Vector code129.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code129.extra 4))⟩]
private def edges129 : List (code129.Vertex × code129.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code129.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code129.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code129.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw129 : bfsCheck 13 (adjData adj129) (witnessData witness129) = true :=
  Eq.refl true
private theorem scoresRaw129 : scoresCheck 13 2 (witnessData witness129) scaled129.toList = true :=
  Eq.refl true
private theorem marginRaw129 : marginCheck 13 (adjData adj129) scaled129.toList = true :=
  Eq.refl true
private theorem increasingRaw129 : increasing (vertices129.toList.map (vertexKey code129)) = true :=
  Eq.refl true
private theorem edgesRaw129 : ((orderedEdges code129) == edges129) = true :=
  Eq.refl true
private theorem adjRaw129 :
    ((predecessorsFrom code129 vertices129 edges129).toList == adj129.toList) = true :=
  Eq.refl true

private theorem adjChecked129 :
    (letI := codeOrder code129; indexedPredecessors code129.graph) = adj129 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code129 vertices129 increasingRaw129,
    beq_iff_eq.mp edgesRaw129]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw129)

private theorem strict129 :
    4 * codeD code129 < (Fintype.card code129.Vertex - 6) * codeC code129 :=
  MostafaFinal.strict_of_compact code129 adj129 witness129 scaled129 2
    adjChecked129.symm bfsRaw129 scoresRaw129 marginRaw129

private theorem decoded129 : decodeKey 4 [16, 289, 291, 561, 820] = some code129 := by
  have hserial : serialCode code129 = [16, 289, 291, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code129 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 290, 561, 821],
  [16, 289, 290, 562, 820],
  [16, 289, 290, 563, 819],
  [16, 289, 291, 560, 821],
  [16, 289, 291, 561, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code125, code126, code127, code128, code129] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded125, decoded126, decoded127, decoded128, decoded129]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict125
  · exact strict126
  · exact strict127
  · exact strict128
  · exact strict129

end ScoreK4From0125To0130
