/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0000To0005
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

namespace ScoreK4From0000To0005

private def code0 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 0, 5].get⟩
private def adj0 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 4], [2, 5, 9], [1, 2], [3, 6], [5, 7], [6, 8], [7, 9], [3, 8]]
private def witness0 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled0 : Vector Nat 10 := #v[0, 16, 36, 44, 0, 16, 8, 4, 8, 16]
private def vertices0 : Vector code0.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code0.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code0.extra 4))⟩]
private def edges0 : List (code0.Vertex × code0.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code0.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code0.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw0 : bfsCheck 10 (adjData adj0) (witnessData witness0) = true :=
  Eq.refl true
private theorem scoresRaw0 : scoresCheck 10 2 (witnessData witness0) scaled0.toList = true :=
  Eq.refl true
private theorem marginRaw0 : marginCheck 10 (adjData adj0) scaled0.toList = true :=
  Eq.refl true
private theorem increasingRaw0 : increasing (vertices0.toList.map (vertexKey code0)) = true :=
  Eq.refl true
private theorem edgesRaw0 : ((orderedEdges code0) == edges0) = true :=
  Eq.refl true
private theorem adjRaw0 :
    ((predecessorsFrom code0 vertices0 edges0).toList == adj0.toList) = true :=
  Eq.refl true

private theorem adjChecked0 :
    (letI := codeOrder code0; indexedPredecessors code0.graph) = adj0 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code0 vertices0 increasingRaw0,
    beq_iff_eq.mp edgesRaw0]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw0)

private theorem strict0 :
    4 * codeD code0 < (Fintype.card code0.Vertex - 6) * codeC code0 :=
  MostafaFinal.strict_of_compact code0 adj0 witness0 scaled0 2
    adjChecked0.symm bfsRaw0 scoresRaw0 marginRaw0

private theorem decoded0 : decodeKey 4 [16, 288, 289, 560, 821] = some code0 := by
  have hserial : serialCode code0 = [16, 288, 289, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code0 (by decide) (by decide +kernel)

private def code1 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 1, 4].get⟩
private def adj1 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 4, 5], [5, 6, 9], [1, 2], [2, 3], [3, 7], [6, 8], [7, 9], [3, 8]]
private def witness1 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled1 : Vector Nat 10 := #v[0, 8, 18, 21, 0, 20, 6, 1, 1, 6]
private def vertices1 : Vector code1.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1.extra 4))⟩]
private def edges1 : List (code1.Vertex × code1.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw1 : bfsCheck 10 (adjData adj1) (witnessData witness1) = true :=
  Eq.refl true
private theorem scoresRaw1 : scoresCheck 10 1 (witnessData witness1) scaled1.toList = true :=
  Eq.refl true
private theorem marginRaw1 : marginCheck 10 (adjData adj1) scaled1.toList = true :=
  Eq.refl true
private theorem increasingRaw1 : increasing (vertices1.toList.map (vertexKey code1)) = true :=
  Eq.refl true
private theorem edgesRaw1 : ((orderedEdges code1) == edges1) = true :=
  Eq.refl true
private theorem adjRaw1 :
    ((predecessorsFrom code1 vertices1 edges1).toList == adj1.toList) = true :=
  Eq.refl true

private theorem adjChecked1 :
    (letI := codeOrder code1; indexedPredecessors code1.graph) = adj1 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code1 vertices1 increasingRaw1,
    beq_iff_eq.mp edgesRaw1]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1)

private theorem strict1 :
    4 * codeD code1 < (Fintype.card code1.Vertex - 6) * codeC code1 :=
  MostafaFinal.strict_of_compact code1 adj1 witness1 scaled1 1
    adjChecked1.symm bfsRaw1 scoresRaw1 marginRaw1

private theorem decoded1 : decodeKey 4 [16, 288, 289, 561, 820] = some code1 := by
  have hserial : serialCode code1 = [16, 288, 289, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code1 (by decide) (by decide +kernel)

private def code2 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 2, 3].get⟩
private def adj2 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 4, 5], [6, 7, 9], [1, 2], [2, 6], [3, 5], [3, 8], [7, 9], [3, 8]]
private def witness2 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled2 : Vector Nat 10 := #v[0, 16, 36, 37, 0, 40, 40, 7, 1, 7]
private def vertices2 : Vector code2.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code2.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code2.extra 4))⟩]
private def edges2 : List (code2.Vertex × code2.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code2.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code2.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code2.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code2.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code2.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw2 : bfsCheck 10 (adjData adj2) (witnessData witness2) = true :=
  Eq.refl true
private theorem scoresRaw2 : scoresCheck 10 2 (witnessData witness2) scaled2.toList = true :=
  Eq.refl true
private theorem marginRaw2 : marginCheck 10 (adjData adj2) scaled2.toList = true :=
  Eq.refl true
private theorem increasingRaw2 : increasing (vertices2.toList.map (vertexKey code2)) = true :=
  Eq.refl true
private theorem edgesRaw2 : ((orderedEdges code2) == edges2) = true :=
  Eq.refl true
private theorem adjRaw2 :
    ((predecessorsFrom code2 vertices2 edges2).toList == adj2.toList) = true :=
  Eq.refl true

private theorem adjChecked2 :
    (letI := codeOrder code2; indexedPredecessors code2.graph) = adj2 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code2 vertices2 increasingRaw2,
    beq_iff_eq.mp edgesRaw2]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw2)

private theorem strict2 :
    4 * codeD code2 < (Fintype.card code2.Vertex - 6) * codeC code2 :=
  MostafaFinal.strict_of_compact code2 adj2 witness2 scaled2 2
    adjChecked2.symm bfsRaw2 scoresRaw2 marginRaw2

private theorem decoded2 : decodeKey 4 [16, 288, 289, 562, 819] = some code2 := by
  have hserial : serialCode code2 = [16, 288, 289, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code2 (by decide) (by decide +kernel)

private def code3 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 0, 4].get⟩
private def adj3 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 6, 9], [1, 5], [2, 4], [3, 7], [6, 8], [7, 9], [3, 8]]
private def witness3 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled3 : Vector Nat 10 := #v[0, 22, 42, 42, 2, 6, 12, 2, 2, 12]
private def vertices3 : Vector code3.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code3.extra 4))⟩]
private def edges3 : List (code3.Vertex × code3.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code3.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code3.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code3.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code3.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code3.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw3 : bfsCheck 10 (adjData adj3) (witnessData witness3) = true :=
  Eq.refl true
private theorem scoresRaw3 : scoresCheck 10 2 (witnessData witness3) scaled3.toList = true :=
  Eq.refl true
private theorem marginRaw3 : marginCheck 10 (adjData adj3) scaled3.toList = true :=
  Eq.refl true
private theorem increasingRaw3 : increasing (vertices3.toList.map (vertexKey code3)) = true :=
  Eq.refl true
private theorem edgesRaw3 : ((orderedEdges code3) == edges3) = true :=
  Eq.refl true
private theorem adjRaw3 :
    ((predecessorsFrom code3 vertices3 edges3).toList == adj3.toList) = true :=
  Eq.refl true

private theorem adjChecked3 :
    (letI := codeOrder code3; indexedPredecessors code3.graph) = adj3 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code3 vertices3 increasingRaw3,
    beq_iff_eq.mp edgesRaw3]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw3)

private theorem strict3 :
    4 * codeD code3 < (Fintype.card code3.Vertex - 6) * codeC code3 :=
  MostafaFinal.strict_of_compact code3 adj3 witness3 scaled3 2
    adjChecked3.symm bfsRaw3 scoresRaw3 marginRaw3

private theorem decoded3 : decodeKey 4 [16, 288, 290, 560, 820] = some code3 := by
  have hserial : serialCode code3 = [16, 288, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code3 (by decide) (by decide +kernel)

private def code4 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 1, 3].get⟩
private def adj4 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 5, 6], [6, 7, 9], [1, 5], [2, 4], [2, 3], [3, 8], [7, 9], [3, 8]]
private def witness4 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled4 : Vector Nat 10 := #v[0, 44, 84, 74, 4, 12, 80, 14, 2, 14]
private def vertices4 : Vector code4.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code4.extra 4))⟩]
private def edges4 : List (code4.Vertex × code4.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code4.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code4.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code4.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw4 : bfsCheck 10 (adjData adj4) (witnessData witness4) = true :=
  Eq.refl true
private theorem scoresRaw4 : scoresCheck 10 4 (witnessData witness4) scaled4.toList = true :=
  Eq.refl true
private theorem marginRaw4 : marginCheck 10 (adjData adj4) scaled4.toList = true :=
  Eq.refl true
private theorem increasingRaw4 : increasing (vertices4.toList.map (vertexKey code4)) = true :=
  Eq.refl true
private theorem edgesRaw4 : ((orderedEdges code4) == edges4) = true :=
  Eq.refl true
private theorem adjRaw4 :
    ((predecessorsFrom code4 vertices4 edges4).toList == adj4.toList) = true :=
  Eq.refl true

private theorem adjChecked4 :
    (letI := codeOrder code4; indexedPredecessors code4.graph) = adj4 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code4 vertices4 increasingRaw4,
    beq_iff_eq.mp edgesRaw4]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw4)

private theorem strict4 :
    4 * codeD code4 < (Fintype.card code4.Vertex - 6) * codeC code4 :=
  MostafaFinal.strict_of_compact code4 adj4 witness4 scaled4 4
    adjChecked4.symm bfsRaw4 scoresRaw4 marginRaw4

private theorem decoded4 : decodeKey 4 [16, 288, 290, 561, 819] = some code4 := by
  have hserial : serialCode code4 = [16, 288, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code4 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 289, 560, 821],
  [16, 288, 289, 561, 820],
  [16, 288, 289, 562, 819],
  [16, 288, 290, 560, 820],
  [16, 288, 290, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code0, code1, code2, code3, code4] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded0, decoded1, decoded2, decoded3, decoded4]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict0
  · exact strict1
  · exact strict2
  · exact strict3
  · exact strict4

end ScoreK4From0000To0005
