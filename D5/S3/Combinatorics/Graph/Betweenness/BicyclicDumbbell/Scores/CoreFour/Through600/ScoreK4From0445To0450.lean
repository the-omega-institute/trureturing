/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0445To0450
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

namespace ScoreK4From0445To0450

private def code445 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 3, 0, 5].get⟩
private def adj445 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 10, 14], [3, 4], [2, 8], [7, 9], [3, 8], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness445 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (5, 2), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled445 : Vector Nat 15 := #v[0, 26, 54, 102, 50, 94, 58, 14, 22, 30, 31, 13, 4, 13, 31]
private def vertices445 : Vector code445.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code445.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code445.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code445.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code445.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code445.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code445.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code445.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code445.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code445.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code445.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code445.extra 4))⟩]
private def edges445 : List (code445.Vertex × code445.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code445.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code445.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code445.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code445.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code445.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code445.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code445.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code445.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code445.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code445.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code445.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code445.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code445.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code445.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code445.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code445.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code445.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code445.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code445.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code445.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code445.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code445.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw445 : bfsCheck 15 (adjData adj445) (witnessData witness445) = true :=
  Eq.refl true
private theorem scoresRaw445 : scoresCheck 15 2 (witnessData witness445) scaled445.toList = true :=
  Eq.refl true
private theorem marginRaw445 : marginCheck 15 (adjData adj445) scaled445.toList = true :=
  Eq.refl true
private theorem increasingRaw445 : increasing (vertices445.toList.map (vertexKey code445)) = true :=
  Eq.refl true
private theorem edgesRaw445 : ((orderedEdges code445) == edges445) = true :=
  Eq.refl true
private theorem adjRaw445 :
    ((predecessorsFrom code445 vertices445 edges445).toList == adj445.toList) = true :=
  Eq.refl true

private theorem adjChecked445 :
    (letI := codeOrder code445; indexedPredecessors code445.graph) = adj445 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code445 vertices445 increasingRaw445,
    beq_iff_eq.mp edgesRaw445]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw445)

private theorem strict445 :
    4 * codeD code445 < (Fintype.card code445.Vertex - 6) * codeC code445 :=
  MostafaFinal.strict_of_compact code445 adj445 witness445 scaled445 2
    adjChecked445.symm bfsRaw445 scoresRaw445 marginRaw445

private theorem decoded445 : decodeKey 4 [17, 290, 291, 560, 821] = some code445 := by
  have hserial : serialCode code445 = [17, 290, 291, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code445 (by decide) (by decide +kernel)

private def code446 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 3, 1, 4].get⟩
private def adj446 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 10], [2, 6], [10, 11, 14], [3, 4], [2, 8], [7, 9], [3, 8], [3, 5], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness446 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled446 : Vector Nat 15 := #v[0, 13, 27, 51, 25, 41, 29, 7, 11, 15, 45, 11, 1, 1, 11]
private def vertices446 : Vector code446.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code446.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code446.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code446.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code446.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code446.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code446.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code446.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code446.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code446.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code446.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code446.extra 4))⟩]
private def edges446 : List (code446.Vertex × code446.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code446.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code446.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code446.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code446.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code446.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code446.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code446.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code446.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code446.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code446.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code446.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code446.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code446.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code446.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code446.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code446.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code446.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code446.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code446.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code446.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code446.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code446.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw446 : bfsCheck 15 (adjData adj446) (witnessData witness446) = true :=
  Eq.refl true
private theorem scoresRaw446 : scoresCheck 15 1 (witnessData witness446) scaled446.toList = true :=
  Eq.refl true
private theorem marginRaw446 : marginCheck 15 (adjData adj446) scaled446.toList = true :=
  Eq.refl true
private theorem increasingRaw446 : increasing (vertices446.toList.map (vertexKey code446)) = true :=
  Eq.refl true
private theorem edgesRaw446 : ((orderedEdges code446) == edges446) = true :=
  Eq.refl true
private theorem adjRaw446 :
    ((predecessorsFrom code446 vertices446 edges446).toList == adj446.toList) = true :=
  Eq.refl true

private theorem adjChecked446 :
    (letI := codeOrder code446; indexedPredecessors code446.graph) = adj446 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code446 vertices446 increasingRaw446,
    beq_iff_eq.mp edgesRaw446]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw446)

private theorem strict446 :
    4 * codeD code446 < (Fintype.card code446.Vertex - 6) * codeC code446 :=
  MostafaFinal.strict_of_compact code446 adj446 witness446 scaled446 1
    adjChecked446.symm bfsRaw446 scoresRaw446 marginRaw446

private theorem decoded446 : decodeKey 4 [17, 290, 291, 561, 820] = some code446 := by
  have hserial : serialCode code446 = [17, 290, 291, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code446 (by decide) (by decide +kernel)

private def code447 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 3, 2, 3].get⟩
private def adj447 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 10], [2, 6], [11, 12, 14], [3, 4], [2, 8], [7, 9], [3, 8], [3, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness447 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (8, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (6, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (8, 2), (5, 2), (7, 2), (2, 2), (6, 2), (8, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled447 : Vector Nat 15 := #v[0, 26, 54, 102, 50, 67, 58, 14, 22, 30, 90, 80, 12, 1, 12]
private def vertices447 : Vector code447.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code447.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code447.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code447.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code447.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code447.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code447.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code447.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code447.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code447.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code447.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code447.extra 4))⟩]
private def edges447 : List (code447.Vertex × code447.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code447.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code447.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code447.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code447.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code447.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code447.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code447.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code447.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code447.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code447.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code447.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code447.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code447.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code447.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code447.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code447.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code447.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code447.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code447.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code447.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code447.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code447.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw447 : bfsCheck 15 (adjData adj447) (witnessData witness447) = true :=
  Eq.refl true
private theorem scoresRaw447 : scoresCheck 15 2 (witnessData witness447) scaled447.toList = true :=
  Eq.refl true
private theorem marginRaw447 : marginCheck 15 (adjData adj447) scaled447.toList = true :=
  Eq.refl true
private theorem increasingRaw447 : increasing (vertices447.toList.map (vertexKey code447)) = true :=
  Eq.refl true
private theorem edgesRaw447 : ((orderedEdges code447) == edges447) = true :=
  Eq.refl true
private theorem adjRaw447 :
    ((predecessorsFrom code447 vertices447 edges447).toList == adj447.toList) = true :=
  Eq.refl true

private theorem adjChecked447 :
    (letI := codeOrder code447; indexedPredecessors code447.graph) = adj447 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code447 vertices447 increasingRaw447,
    beq_iff_eq.mp edgesRaw447]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw447)

private theorem strict447 :
    4 * codeD code447 < (Fintype.card code447.Vertex - 6) * codeC code447 :=
  MostafaFinal.strict_of_compact code447 adj447 witness447 scaled447 2
    adjChecked447.symm bfsRaw447 scoresRaw447 marginRaw447

private theorem decoded447 : decodeKey 4 [17, 290, 291, 562, 819] = some code447 := by
  have hserial : serialCode code447 = [17, 290, 291, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code447 (by decide) (by decide +kernel)

private def code448 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 4, 0, 4].get⟩
private def adj448 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 10], [2, 6], [3, 11, 14], [3, 4], [2, 8], [7, 9], [8, 10], [3, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness448 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled448 : Vector Nat 15 := #v[0, 26, 62, 101, 54, 82, 60, 19, 20, 26, 34, 22, 2, 2, 22]
private def vertices448 : Vector code448.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code448.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code448.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code448.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code448.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code448.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code448.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code448.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code448.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code448.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code448.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code448.extra 4))⟩]
private def edges448 : List (code448.Vertex × code448.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code448.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code448.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code448.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code448.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code448.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code448.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code448.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code448.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code448.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code448.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code448.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code448.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code448.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code448.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code448.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code448.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code448.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code448.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code448.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code448.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code448.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code448.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw448 : bfsCheck 15 (adjData adj448) (witnessData witness448) = true :=
  Eq.refl true
private theorem scoresRaw448 : scoresCheck 15 2 (witnessData witness448) scaled448.toList = true :=
  Eq.refl true
private theorem marginRaw448 : marginCheck 15 (adjData adj448) scaled448.toList = true :=
  Eq.refl true
private theorem increasingRaw448 : increasing (vertices448.toList.map (vertexKey code448)) = true :=
  Eq.refl true
private theorem edgesRaw448 : ((orderedEdges code448) == edges448) = true :=
  Eq.refl true
private theorem adjRaw448 :
    ((predecessorsFrom code448 vertices448 edges448).toList == adj448.toList) = true :=
  Eq.refl true

private theorem adjChecked448 :
    (letI := codeOrder code448; indexedPredecessors code448.graph) = adj448 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code448 vertices448 increasingRaw448,
    beq_iff_eq.mp edgesRaw448]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw448)

private theorem strict448 :
    4 * codeD code448 < (Fintype.card code448.Vertex - 6) * codeC code448 :=
  MostafaFinal.strict_of_compact code448 adj448 witness448 scaled448 2
    adjChecked448.symm bfsRaw448 scoresRaw448 marginRaw448

private theorem decoded448 : decodeKey 4 [17, 290, 292, 560, 820] = some code448 := by
  have hserial : serialCode code448 = [17, 290, 292, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code448 (by decide) (by decide +kernel)

private def code449 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 4, 1, 3].get⟩
private def adj449 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 10, 11], [2, 6], [11, 12, 14], [3, 4], [2, 8], [7, 9], [8, 10], [3, 9], [3, 5], [5, 13], [12, 14], [5, 13]]
private def witness449 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (5, 2), (8, 4), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled449 : Vector Nat 15 := #v[0, 52, 124, 202, 108, 134, 120, 38, 40, 52, 68, 160, 24, 2, 24]
private def vertices449 : Vector code449.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code449.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code449.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code449.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code449.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code449.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code449.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code449.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code449.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code449.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code449.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code449.extra 4))⟩]
private def edges449 : List (code449.Vertex × code449.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code449.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code449.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code449.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code449.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code449.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code449.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code449.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code449.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code449.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code449.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code449.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code449.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code449.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code449.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code449.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code449.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code449.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code449.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code449.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code449.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code449.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code449.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw449 : bfsCheck 15 (adjData adj449) (witnessData witness449) = true :=
  Eq.refl true
private theorem scoresRaw449 : scoresCheck 15 4 (witnessData witness449) scaled449.toList = true :=
  Eq.refl true
private theorem marginRaw449 : marginCheck 15 (adjData adj449) scaled449.toList = true :=
  Eq.refl true
private theorem increasingRaw449 : increasing (vertices449.toList.map (vertexKey code449)) = true :=
  Eq.refl true
private theorem edgesRaw449 : ((orderedEdges code449) == edges449) = true :=
  Eq.refl true
private theorem adjRaw449 :
    ((predecessorsFrom code449 vertices449 edges449).toList == adj449.toList) = true :=
  Eq.refl true

private theorem adjChecked449 :
    (letI := codeOrder code449; indexedPredecessors code449.graph) = adj449 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code449 vertices449 increasingRaw449,
    beq_iff_eq.mp edgesRaw449]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw449)

private theorem strict449 :
    4 * codeD code449 < (Fintype.card code449.Vertex - 6) * codeC code449 :=
  MostafaFinal.strict_of_compact code449 adj449 witness449 scaled449 4
    adjChecked449.symm bfsRaw449 scoresRaw449 marginRaw449

private theorem decoded449 : decodeKey 4 [17, 290, 292, 561, 819] = some code449 := by
  have hserial : serialCode code449 = [17, 290, 292, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code449 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 290, 291, 560, 821],
  [17, 290, 291, 561, 820],
  [17, 290, 291, 562, 819],
  [17, 290, 292, 560, 820],
  [17, 290, 292, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code445, code446, code447, code448, code449] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded445, decoded446, decoded447, decoded448, decoded449]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict445
  · exact strict446
  · exact strict447
  · exact strict448
  · exact strict449

end ScoreK4From0445To0450
