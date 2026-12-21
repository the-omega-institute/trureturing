/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0030To0035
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

namespace ScoreK4From0030To0035

private def code30 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 0, 3].get⟩
private def adj30 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [4, 5, 7], [1, 5], [2, 8, 10], [2, 3], [1, 7], [2, 6], [4, 9], [8, 10], [4, 9]]
private def witness30 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 4), (6, 4), (3, 2), (5, 2), (2, 2), (4, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled30 : Vector Nat 11 := #v[0, 44, 104, 30, 86, 42, 30, 42, 16, 2, 16]
private def vertices30 : Vector code30.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code30.extra 4))⟩]
private def edges30 : List (code30.Vertex × code30.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code30.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code30.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code30.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code30.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw30 : bfsCheck 11 (adjData adj30) (witnessData witness30) = true :=
  Eq.refl true
private theorem scoresRaw30 : scoresCheck 11 4 (witnessData witness30) scaled30.toList = true :=
  Eq.refl true
private theorem marginRaw30 : marginCheck 11 (adjData adj30) scaled30.toList = true :=
  Eq.refl true
private theorem increasingRaw30 : increasing (vertices30.toList.map (vertexKey code30)) = true :=
  Eq.refl true
private theorem edgesRaw30 : ((orderedEdges code30) == edges30) = true :=
  Eq.refl true
private theorem adjRaw30 :
    ((predecessorsFrom code30 vertices30 edges30).toList == adj30.toList) = true :=
  Eq.refl true

private theorem adjChecked30 :
    (letI := codeOrder code30; indexedPredecessors code30.graph) = adj30 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code30 vertices30 increasingRaw30,
    beq_iff_eq.mp edgesRaw30]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw30)

private theorem strict30 :
    4 * codeD code30 < (Fintype.card code30.Vertex - 6) * codeC code30 :=
  MostafaFinal.strict_of_compact code30 adj30 witness30 scaled30 4
    adjChecked30.symm bfsRaw30 scoresRaw30 marginRaw30

private theorem decoded30 : decodeKey 4 [16, 290, 290, 560, 819] = some code30 := by
  have hserial : serialCode code30 = [16, 290, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code30 (by decide) (by decide +kernel)

private def code31 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 0, 5].get⟩
private def adj31 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 5], [3, 6, 10], [2, 3], [4, 7], [6, 8], [7, 9], [8, 10], [4, 9]]
private def witness31 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled31 : Vector Nat 11 := #v[0, 18, 32, 48, 54, 0, 19, 9, 4, 9, 19]
private def vertices31 : Vector code31.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code31.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code31.extra 4))⟩]
private def edges31 : List (code31.Vertex × code31.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code31.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code31.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw31 : bfsCheck 11 (adjData adj31) (witnessData witness31) = true :=
  Eq.refl true
private theorem scoresRaw31 : scoresCheck 11 2 (witnessData witness31) scaled31.toList = true :=
  Eq.refl true
private theorem marginRaw31 : marginCheck 11 (adjData adj31) scaled31.toList = true :=
  Eq.refl true
private theorem increasingRaw31 : increasing (vertices31.toList.map (vertexKey code31)) = true :=
  Eq.refl true
private theorem edgesRaw31 : ((orderedEdges code31) == edges31) = true :=
  Eq.refl true
private theorem adjRaw31 :
    ((predecessorsFrom code31 vertices31 edges31).toList == adj31.toList) = true :=
  Eq.refl true

private theorem adjChecked31 :
    (letI := codeOrder code31; indexedPredecessors code31.graph) = adj31 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code31 vertices31 increasingRaw31,
    beq_iff_eq.mp edgesRaw31]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw31)

private theorem strict31 :
    4 * codeD code31 < (Fintype.card code31.Vertex - 6) * codeC code31 :=
  MostafaFinal.strict_of_compact code31 adj31 witness31 scaled31 2
    adjChecked31.symm bfsRaw31 scoresRaw31 marginRaw31

private theorem decoded31 : decodeKey 4 [17, 288, 289, 560, 821] = some code31 := by
  have hserial : serialCode code31 = [17, 288, 289, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code31 (by decide) (by decide +kernel)

private def code32 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 1, 4].get⟩
private def adj32 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [6, 7, 10], [2, 3], [3, 4], [4, 8], [7, 9], [8, 10], [4, 9]]
private def witness32 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled32 : Vector Nat 11 := #v[0, 9, 16, 24, 25, 0, 25, 7, 1, 1, 7]
private def vertices32 : Vector code32.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code32.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code32.extra 4))⟩]
private def edges32 : List (code32.Vertex × code32.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code32.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code32.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw32 : bfsCheck 11 (adjData adj32) (witnessData witness32) = true :=
  Eq.refl true
private theorem scoresRaw32 : scoresCheck 11 1 (witnessData witness32) scaled32.toList = true :=
  Eq.refl true
private theorem marginRaw32 : marginCheck 11 (adjData adj32) scaled32.toList = true :=
  Eq.refl true
private theorem increasingRaw32 : increasing (vertices32.toList.map (vertexKey code32)) = true :=
  Eq.refl true
private theorem edgesRaw32 : ((orderedEdges code32) == edges32) = true :=
  Eq.refl true
private theorem adjRaw32 :
    ((predecessorsFrom code32 vertices32 edges32).toList == adj32.toList) = true :=
  Eq.refl true

private theorem adjChecked32 :
    (letI := codeOrder code32; indexedPredecessors code32.graph) = adj32 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code32 vertices32 increasingRaw32,
    beq_iff_eq.mp edgesRaw32]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw32)

private theorem strict32 :
    4 * codeD code32 < (Fintype.card code32.Vertex - 6) * codeC code32 :=
  MostafaFinal.strict_of_compact code32 adj32 witness32 scaled32 1
    adjChecked32.symm bfsRaw32 scoresRaw32 marginRaw32

private theorem decoded32 : decodeKey 4 [17, 288, 289, 561, 820] = some code32 := by
  have hserial : serialCode code32 = [17, 288, 289, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code32 (by decide) (by decide +kernel)

private def code33 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 2, 3].get⟩
private def adj33 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [7, 8, 10], [2, 3], [3, 7], [4, 6], [4, 9], [8, 10], [4, 9]]
private def witness33 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled33 : Vector Nat 11 := #v[0, 18, 32, 48, 43, 0, 50, 48, 8, 1, 8]
private def vertices33 : Vector code33.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code33.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code33.extra 4))⟩]
private def edges33 : List (code33.Vertex × code33.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code33.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code33.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw33 : bfsCheck 11 (adjData adj33) (witnessData witness33) = true :=
  Eq.refl true
private theorem scoresRaw33 : scoresCheck 11 2 (witnessData witness33) scaled33.toList = true :=
  Eq.refl true
private theorem marginRaw33 : marginCheck 11 (adjData adj33) scaled33.toList = true :=
  Eq.refl true
private theorem increasingRaw33 : increasing (vertices33.toList.map (vertexKey code33)) = true :=
  Eq.refl true
private theorem edgesRaw33 : ((orderedEdges code33) == edges33) = true :=
  Eq.refl true
private theorem adjRaw33 :
    ((predecessorsFrom code33 vertices33 edges33).toList == adj33.toList) = true :=
  Eq.refl true

private theorem adjChecked33 :
    (letI := codeOrder code33; indexedPredecessors code33.graph) = adj33 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code33 vertices33 increasingRaw33,
    beq_iff_eq.mp edgesRaw33]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw33)

private theorem strict33 :
    4 * codeD code33 < (Fintype.card code33.Vertex - 6) * codeC code33 :=
  MostafaFinal.strict_of_compact code33 adj33 witness33 scaled33 2
    adjChecked33.symm bfsRaw33 scoresRaw33 marginRaw33

private theorem decoded33 : decodeKey 4 [17, 288, 289, 562, 819] = some code33 := by
  have hserial : serialCode code33 = [17, 288, 289, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code33 (by decide) (by decide +kernel)

private def code34 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 0, 4].get⟩
private def adj34 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 7, 10], [2, 6], [3, 5], [4, 8], [7, 9], [8, 10], [4, 9]]
private def witness34 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled34 : Vector Nat 11 := #v[0, 18, 38, 53, 50, 3, 6, 14, 2, 2, 14]
private def vertices34 : Vector code34.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code34.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code34.extra 4))⟩]
private def edges34 : List (code34.Vertex × code34.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code34.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code34.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw34 : bfsCheck 11 (adjData adj34) (witnessData witness34) = true :=
  Eq.refl true
private theorem scoresRaw34 : scoresCheck 11 2 (witnessData witness34) scaled34.toList = true :=
  Eq.refl true
private theorem marginRaw34 : marginCheck 11 (adjData adj34) scaled34.toList = true :=
  Eq.refl true
private theorem increasingRaw34 : increasing (vertices34.toList.map (vertexKey code34)) = true :=
  Eq.refl true
private theorem edgesRaw34 : ((orderedEdges code34) == edges34) = true :=
  Eq.refl true
private theorem adjRaw34 :
    ((predecessorsFrom code34 vertices34 edges34).toList == adj34.toList) = true :=
  Eq.refl true

private theorem adjChecked34 :
    (letI := codeOrder code34; indexedPredecessors code34.graph) = adj34 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code34 vertices34 increasingRaw34,
    beq_iff_eq.mp edgesRaw34]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw34)

private theorem strict34 :
    4 * codeD code34 < (Fintype.card code34.Vertex - 6) * codeC code34 :=
  MostafaFinal.strict_of_compact code34 adj34 witness34 scaled34 2
    adjChecked34.symm bfsRaw34 scoresRaw34 marginRaw34

private theorem decoded34 : decodeKey 4 [17, 288, 290, 560, 820] = some code34 := by
  have hserial : serialCode code34 = [17, 288, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code34 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 290, 290, 560, 819],
  [17, 288, 289, 560, 821],
  [17, 288, 289, 561, 820],
  [17, 288, 289, 562, 819],
  [17, 288, 290, 560, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code30, code31, code32, code33, code34] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded30, decoded31, decoded32, decoded33, decoded34]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict30
  · exact strict31
  · exact strict32
  · exact strict33
  · exact strict34

end ScoreK4From0030To0035
