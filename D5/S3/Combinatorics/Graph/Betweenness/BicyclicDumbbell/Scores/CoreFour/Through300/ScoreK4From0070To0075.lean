/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0070To0075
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

namespace ScoreK4From0070To0075

private def code70 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 0, 4].get⟩
private def adj70 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 7], [1, 5], [2, 8, 11], [2, 3], [1, 7], [2, 6], [4, 9], [8, 10], [9, 11], [4, 10]]
private def witness70 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled70 : Vector Nat 12 := #v[0, 24, 64, 17, 58, 25, 17, 25, 16, 2, 2, 16]
private def vertices70 : Vector code70.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code70.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code70.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code70.extra 4))⟩]
private def edges70 : List (code70.Vertex × code70.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code70.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code70.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code70.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code70.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code70.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code70.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code70.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code70.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw70 : bfsCheck 12 (adjData adj70) (witnessData witness70) = true :=
  Eq.refl true
private theorem scoresRaw70 : scoresCheck 12 2 (witnessData witness70) scaled70.toList = true :=
  Eq.refl true
private theorem marginRaw70 : marginCheck 12 (adjData adj70) scaled70.toList = true :=
  Eq.refl true
private theorem increasingRaw70 : increasing (vertices70.toList.map (vertexKey code70)) = true :=
  Eq.refl true
private theorem edgesRaw70 : ((orderedEdges code70) == edges70) = true :=
  Eq.refl true
private theorem adjRaw70 :
    ((predecessorsFrom code70 vertices70 edges70).toList == adj70.toList) = true :=
  Eq.refl true

private theorem adjChecked70 :
    (letI := codeOrder code70; indexedPredecessors code70.graph) = adj70 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code70 vertices70 increasingRaw70,
    beq_iff_eq.mp edgesRaw70]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw70)

private theorem strict70 :
    4 * codeD code70 < (Fintype.card code70.Vertex - 6) * codeC code70 :=
  MostafaFinal.strict_of_compact code70 adj70 witness70 scaled70 2
    adjChecked70.symm bfsRaw70 scoresRaw70 marginRaw70

private theorem decoded70 : decodeKey 4 [16, 290, 290, 560, 820] = some code70 := by
  have hserial : serialCode code70 = [16, 290, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code70 (by decide) (by decide +kernel)

private def code71 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 1, 3].get⟩
private def adj71 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [8, 9, 11], [2, 3], [1, 7], [2, 6], [2, 4], [4, 10], [9, 11], [4, 10]]
private def witness71 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (4, 2), (6, 2), (2, 2), (5, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled71 : Vector Nat 12 := #v[0, 48, 128, 34, 98, 50, 34, 50, 112, 18, 2, 18]
private def vertices71 : Vector code71.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code71.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code71.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code71.extra 4))⟩]
private def edges71 : List (code71.Vertex × code71.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code71.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code71.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code71.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code71.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code71.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code71.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code71.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw71 : bfsCheck 12 (adjData adj71) (witnessData witness71) = true :=
  Eq.refl true
private theorem scoresRaw71 : scoresCheck 12 4 (witnessData witness71) scaled71.toList = true :=
  Eq.refl true
private theorem marginRaw71 : marginCheck 12 (adjData adj71) scaled71.toList = true :=
  Eq.refl true
private theorem increasingRaw71 : increasing (vertices71.toList.map (vertexKey code71)) = true :=
  Eq.refl true
private theorem edgesRaw71 : ((orderedEdges code71) == edges71) = true :=
  Eq.refl true
private theorem adjRaw71 :
    ((predecessorsFrom code71 vertices71 edges71).toList == adj71.toList) = true :=
  Eq.refl true

private theorem adjChecked71 :
    (letI := codeOrder code71; indexedPredecessors code71.graph) = adj71 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code71 vertices71 increasingRaw71,
    beq_iff_eq.mp edgesRaw71]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw71)

private theorem strict71 :
    4 * codeD code71 < (Fintype.card code71.Vertex - 6) * codeC code71 :=
  MostafaFinal.strict_of_compact code71 adj71 witness71 scaled71 4
    adjChecked71.symm bfsRaw71 scoresRaw71 marginRaw71

private theorem decoded71 : decodeKey 4 [16, 290, 290, 561, 819] = some code71 := by
  have hserial : serialCode code71 = [16, 290, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code71 (by decide) (by decide +kernel)

private def code72 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 0, 3].get⟩
private def adj72 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 9, 11], [2, 3], [1, 7], [6, 8], [2, 7], [4, 10], [9, 11], [4, 10]]
private def witness72 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled72 : Vector Nat 12 := #v[0, 26, 62, 26, 49, 32, 10, 16, 22, 9, 1, 9]
private def vertices72 : Vector code72.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code72.extra 4))⟩]
private def edges72 : List (code72.Vertex × code72.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code72.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code72.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code72.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code72.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw72 : bfsCheck 12 (adjData adj72) (witnessData witness72) = true :=
  Eq.refl true
private theorem scoresRaw72 : scoresCheck 12 2 (witnessData witness72) scaled72.toList = true :=
  Eq.refl true
private theorem marginRaw72 : marginCheck 12 (adjData adj72) scaled72.toList = true :=
  Eq.refl true
private theorem increasingRaw72 : increasing (vertices72.toList.map (vertexKey code72)) = true :=
  Eq.refl true
private theorem edgesRaw72 : ((orderedEdges code72) == edges72) = true :=
  Eq.refl true
private theorem adjRaw72 :
    ((predecessorsFrom code72 vertices72 edges72).toList == adj72.toList) = true :=
  Eq.refl true

private theorem adjChecked72 :
    (letI := codeOrder code72; indexedPredecessors code72.graph) = adj72 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code72 vertices72 increasingRaw72,
    beq_iff_eq.mp edgesRaw72]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw72)

private theorem strict72 :
    4 * codeD code72 < (Fintype.card code72.Vertex - 6) * codeC code72 :=
  MostafaFinal.strict_of_compact code72 adj72 witness72 scaled72 2
    adjChecked72.symm bfsRaw72 scoresRaw72 marginRaw72

private theorem decoded72 : decodeKey 4 [16, 290, 291, 560, 819] = some code72 := by
  have hserial : serialCode code72 = [16, 290, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code72 (by decide) (by decide +kernel)

private def code73 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 0, 6].get⟩
private def adj73 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 5], [3, 6, 11], [2, 3], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]
private def witness73 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled73 : Vector Nat 12 := #v[0, 10, 18, 28, 33, 0, 13, 8, 3, 3, 8, 13]
private def vertices73 : Vector code73.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code73.extra 4))⟩]
private def edges73 : List (code73.Vertex × code73.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw73 : bfsCheck 12 (adjData adj73) (witnessData witness73) = true :=
  Eq.refl true
private theorem scoresRaw73 : scoresCheck 12 1 (witnessData witness73) scaled73.toList = true :=
  Eq.refl true
private theorem marginRaw73 : marginCheck 12 (adjData adj73) scaled73.toList = true :=
  Eq.refl true
private theorem increasingRaw73 : increasing (vertices73.toList.map (vertexKey code73)) = true :=
  Eq.refl true
private theorem edgesRaw73 : ((orderedEdges code73) == edges73) = true :=
  Eq.refl true
private theorem adjRaw73 :
    ((predecessorsFrom code73 vertices73 edges73).toList == adj73.toList) = true :=
  Eq.refl true

private theorem adjChecked73 :
    (letI := codeOrder code73; indexedPredecessors code73.graph) = adj73 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code73 vertices73 increasingRaw73,
    beq_iff_eq.mp edgesRaw73]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw73)

private theorem strict73 :
    4 * codeD code73 < (Fintype.card code73.Vertex - 6) * codeC code73 :=
  MostafaFinal.strict_of_compact code73 adj73 witness73 scaled73 1
    adjChecked73.symm bfsRaw73 scoresRaw73 marginRaw73

private theorem decoded73 : decodeKey 4 [17, 288, 289, 560, 822] = some code73 := by
  have hserial : serialCode code73 = [17, 288, 289, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code73 (by decide) (by decide +kernel)

private def code74 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 1, 5].get⟩
private def adj74 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [6, 7, 11], [2, 3], [3, 4], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]
private def witness74 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (3, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled74 : Vector Nat 12 := #v[0, 20, 36, 56, 64, 0, 60, 22, 10, 4, 10, 22]
private def vertices74 : Vector code74.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code74.extra 4))⟩]
private def edges74 : List (code74.Vertex × code74.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw74 : bfsCheck 12 (adjData adj74) (witnessData witness74) = true :=
  Eq.refl true
private theorem scoresRaw74 : scoresCheck 12 2 (witnessData witness74) scaled74.toList = true :=
  Eq.refl true
private theorem marginRaw74 : marginCheck 12 (adjData adj74) scaled74.toList = true :=
  Eq.refl true
private theorem increasingRaw74 : increasing (vertices74.toList.map (vertexKey code74)) = true :=
  Eq.refl true
private theorem edgesRaw74 : ((orderedEdges code74) == edges74) = true :=
  Eq.refl true
private theorem adjRaw74 :
    ((predecessorsFrom code74 vertices74 edges74).toList == adj74.toList) = true :=
  Eq.refl true

private theorem adjChecked74 :
    (letI := codeOrder code74; indexedPredecessors code74.graph) = adj74 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code74 vertices74 increasingRaw74,
    beq_iff_eq.mp edgesRaw74]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw74)

private theorem strict74 :
    4 * codeD code74 < (Fintype.card code74.Vertex - 6) * codeC code74 :=
  MostafaFinal.strict_of_compact code74 adj74 witness74 scaled74 2
    adjChecked74.symm bfsRaw74 scoresRaw74 marginRaw74

private theorem decoded74 : decodeKey 4 [17, 288, 289, 561, 821] = some code74 := by
  have hserial : serialCode code74 = [17, 288, 289, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code74 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 290, 290, 560, 820],
  [16, 290, 290, 561, 819],
  [16, 290, 291, 560, 819],
  [17, 288, 289, 560, 822],
  [17, 288, 289, 561, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code70, code71, code72, code73, code74] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded70, decoded71, decoded72, decoded73, decoded74]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict70
  · exact strict71
  · exact strict72
  · exact strict73
  · exact strict74

end ScoreK4From0070To0075
