/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0485To0490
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

namespace ScoreK4From0485To0490

private def code485 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 2, 2, 1, 4].get⟩
private def adj485 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 9, 10], [2, 7], [10, 11, 14], [4, 5], [2, 9], [4, 8], [4, 6], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness485 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (4, 1), (8, 2), (5, 1), (4, 1), (5, 1), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled485 : Vector Nat 15 := #v[0, 26, 70, 48, 100, 37, 82, 43, 37, 43, 90, 22, 2, 2, 22]
private def vertices485 : Vector code485.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code485.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code485.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code485.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code485.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code485.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code485.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code485.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code485.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code485.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code485.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code485.extra 4))⟩]
private def edges485 : List (code485.Vertex × code485.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code485.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code485.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code485.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code485.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code485.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code485.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code485.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code485.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code485.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code485.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code485.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code485.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code485.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code485.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code485.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code485.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code485.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code485.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code485.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code485.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code485.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code485.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw485 : bfsCheck 15 (adjData adj485) (witnessData witness485) = true :=
  Eq.refl true
private theorem scoresRaw485 : scoresCheck 15 2 (witnessData witness485) scaled485.toList = true :=
  Eq.refl true
private theorem marginRaw485 : marginCheck 15 (adjData adj485) scaled485.toList = true :=
  Eq.refl true
private theorem increasingRaw485 : increasing (vertices485.toList.map (vertexKey code485)) = true :=
  Eq.refl true
private theorem edgesRaw485 : ((orderedEdges code485) == edges485) = true :=
  Eq.refl true
private theorem adjRaw485 :
    ((predecessorsFrom code485 vertices485 edges485).toList == adj485.toList) = true :=
  Eq.refl true

private theorem adjChecked485 :
    (letI := codeOrder code485; indexedPredecessors code485.graph) = adj485 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code485 vertices485 increasingRaw485,
    beq_iff_eq.mp edgesRaw485]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw485)

private theorem strict485 :
    4 * codeD code485 < (Fintype.card code485.Vertex - 6) * codeC code485 :=
  MostafaFinal.strict_of_compact code485 adj485 witness485 scaled485 2
    adjChecked485.symm bfsRaw485 scoresRaw485 marginRaw485

private theorem decoded485 : decodeKey 4 [18, 290, 290, 561, 820] = some code485 := by
  have hserial : serialCode code485 = [18, 290, 290, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code485 (by decide) (by decide +kernel)

private def code486 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 2, 2, 2, 3].get⟩
private def adj486 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 9, 10], [2, 7], [11, 12, 14], [4, 5], [2, 9], [4, 8], [4, 11], [6, 10], [6, 13], [12, 14], [6, 13]]
private def witness486 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (4, 1), (9, 2), (5, 1), (4, 1), (5, 1), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (8, 2), (4, 1), (3, 1), (4, 1), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (6, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (7, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 1), (5, 1), (0, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (5, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (8, 4), (9, 4), (5, 2), (7, 2), (2, 2), (6, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled486 : Vector Nat 15 := #v[0, 52, 140, 96, 200, 74, 134, 86, 74, 86, 180, 160, 24, 2, 24]
private def vertices486 : Vector code486.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code486.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code486.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code486.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code486.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code486.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code486.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code486.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code486.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code486.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code486.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code486.extra 4))⟩]
private def edges486 : List (code486.Vertex × code486.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code486.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code486.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code486.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code486.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code486.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code486.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code486.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code486.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code486.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code486.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code486.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code486.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code486.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code486.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code486.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code486.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code486.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code486.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code486.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code486.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code486.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code486.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw486 : bfsCheck 15 (adjData adj486) (witnessData witness486) = true :=
  Eq.refl true
private theorem scoresRaw486 : scoresCheck 15 4 (witnessData witness486) scaled486.toList = true :=
  Eq.refl true
private theorem marginRaw486 : marginCheck 15 (adjData adj486) scaled486.toList = true :=
  Eq.refl true
private theorem increasingRaw486 : increasing (vertices486.toList.map (vertexKey code486)) = true :=
  Eq.refl true
private theorem edgesRaw486 : ((orderedEdges code486) == edges486) = true :=
  Eq.refl true
private theorem adjRaw486 :
    ((predecessorsFrom code486 vertices486 edges486).toList == adj486.toList) = true :=
  Eq.refl true

private theorem adjChecked486 :
    (letI := codeOrder code486; indexedPredecessors code486.graph) = adj486 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code486 vertices486 increasingRaw486,
    beq_iff_eq.mp edgesRaw486]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw486)

private theorem strict486 :
    4 * codeD code486 < (Fintype.card code486.Vertex - 6) * codeC code486 :=
  MostafaFinal.strict_of_compact code486 adj486 witness486 scaled486 4
    adjChecked486.symm bfsRaw486 scoresRaw486 marginRaw486

private theorem decoded486 : decodeKey 4 [18, 290, 290, 562, 819] = some code486 := by
  have hserial : serialCode code486 = [18, 290, 290, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code486 (by decide) (by decide +kernel)

private def code487 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 2, 3, 0, 4].get⟩
private def adj487 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 10], [2, 7], [4, 11, 14], [4, 5], [2, 9], [8, 10], [4, 9], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness487 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 1), (5, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled487 : Vector Nat 15 := #v[0, 13, 36, 24, 48, 29, 41, 31, 9, 11, 13, 11, 1, 1, 11]
private def vertices487 : Vector code487.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code487.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code487.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code487.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code487.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code487.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code487.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code487.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code487.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code487.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code487.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code487.extra 4))⟩]
private def edges487 : List (code487.Vertex × code487.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code487.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code487.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code487.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code487.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code487.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code487.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code487.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code487.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code487.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code487.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code487.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code487.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code487.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code487.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code487.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code487.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code487.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code487.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code487.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code487.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code487.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code487.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw487 : bfsCheck 15 (adjData adj487) (witnessData witness487) = true :=
  Eq.refl true
private theorem scoresRaw487 : scoresCheck 15 1 (witnessData witness487) scaled487.toList = true :=
  Eq.refl true
private theorem marginRaw487 : marginCheck 15 (adjData adj487) scaled487.toList = true :=
  Eq.refl true
private theorem increasingRaw487 : increasing (vertices487.toList.map (vertexKey code487)) = true :=
  Eq.refl true
private theorem edgesRaw487 : ((orderedEdges code487) == edges487) = true :=
  Eq.refl true
private theorem adjRaw487 :
    ((predecessorsFrom code487 vertices487 edges487).toList == adj487.toList) = true :=
  Eq.refl true

private theorem adjChecked487 :
    (letI := codeOrder code487; indexedPredecessors code487.graph) = adj487 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code487 vertices487 increasingRaw487,
    beq_iff_eq.mp edgesRaw487]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw487)

private theorem strict487 :
    4 * codeD code487 < (Fintype.card code487.Vertex - 6) * codeC code487 :=
  MostafaFinal.strict_of_compact code487 adj487 witness487 scaled487 1
    adjChecked487.symm bfsRaw487 scoresRaw487 marginRaw487

private theorem decoded487 : decodeKey 4 [18, 290, 291, 560, 820] = some code487 := by
  have hserial : serialCode code487 = [18, 290, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code487 (by decide) (by decide +kernel)

private def code488 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 2, 3, 1, 3].get⟩
private def adj488 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 10, 11], [2, 7], [11, 12, 14], [4, 5], [2, 9], [8, 10], [4, 9], [4, 6], [6, 13], [12, 14], [6, 13]]
private def witness488 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (8, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (7, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (4, 2), (6, 2), (2, 2), (5, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled488 : Vector Nat 15 := #v[0, 26, 72, 48, 96, 58, 67, 62, 18, 22, 26, 80, 12, 1, 12]
private def vertices488 : Vector code488.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code488.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code488.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code488.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code488.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code488.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code488.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code488.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code488.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code488.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code488.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code488.extra 4))⟩]
private def edges488 : List (code488.Vertex × code488.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code488.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code488.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code488.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code488.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code488.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code488.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code488.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code488.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code488.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code488.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code488.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code488.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code488.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code488.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code488.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code488.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code488.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code488.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code488.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code488.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code488.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code488.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw488 : bfsCheck 15 (adjData adj488) (witnessData witness488) = true :=
  Eq.refl true
private theorem scoresRaw488 : scoresCheck 15 2 (witnessData witness488) scaled488.toList = true :=
  Eq.refl true
private theorem marginRaw488 : marginCheck 15 (adjData adj488) scaled488.toList = true :=
  Eq.refl true
private theorem increasingRaw488 : increasing (vertices488.toList.map (vertexKey code488)) = true :=
  Eq.refl true
private theorem edgesRaw488 : ((orderedEdges code488) == edges488) = true :=
  Eq.refl true
private theorem adjRaw488 :
    ((predecessorsFrom code488 vertices488 edges488).toList == adj488.toList) = true :=
  Eq.refl true

private theorem adjChecked488 :
    (letI := codeOrder code488; indexedPredecessors code488.graph) = adj488 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code488 vertices488 increasingRaw488,
    beq_iff_eq.mp edgesRaw488]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw488)

private theorem strict488 :
    4 * codeD code488 < (Fintype.card code488.Vertex - 6) * codeC code488 :=
  MostafaFinal.strict_of_compact code488 adj488 witness488 scaled488 2
    adjChecked488.symm bfsRaw488 scoresRaw488 marginRaw488

private theorem decoded488 : decodeKey 4 [18, 290, 291, 561, 819] = some code488 := by
  have hserial : serialCode code488 = [18, 290, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code488 (by decide) (by decide +kernel)

private def code489 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 2, 4, 0, 3].get⟩
private def adj489 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 11], [2, 7], [4, 12, 14], [4, 5], [2, 9], [8, 10], [9, 11], [4, 10], [6, 13], [12, 14], [6, 13]]
private def witness489 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 2), (5, 2), (2, 2), (4, 2), (7, 4), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled489 : Vector Nat 15 := #v[0, 52, 158, 96, 184, 120, 134, 124, 48, 44, 48, 58, 24, 2, 24]
private def vertices489 : Vector code489.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code489.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code489.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code489.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code489.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code489.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code489.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code489.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code489.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code489.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code489.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code489.extra 4))⟩]
private def edges489 : List (code489.Vertex × code489.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code489.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code489.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code489.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code489.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code489.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code489.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code489.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code489.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code489.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code489.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code489.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code489.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code489.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code489.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code489.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code489.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code489.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code489.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code489.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code489.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code489.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code489.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw489 : bfsCheck 15 (adjData adj489) (witnessData witness489) = true :=
  Eq.refl true
private theorem scoresRaw489 : scoresCheck 15 4 (witnessData witness489) scaled489.toList = true :=
  Eq.refl true
private theorem marginRaw489 : marginCheck 15 (adjData adj489) scaled489.toList = true :=
  Eq.refl true
private theorem increasingRaw489 : increasing (vertices489.toList.map (vertexKey code489)) = true :=
  Eq.refl true
private theorem edgesRaw489 : ((orderedEdges code489) == edges489) = true :=
  Eq.refl true
private theorem adjRaw489 :
    ((predecessorsFrom code489 vertices489 edges489).toList == adj489.toList) = true :=
  Eq.refl true

private theorem adjChecked489 :
    (letI := codeOrder code489; indexedPredecessors code489.graph) = adj489 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code489 vertices489 increasingRaw489,
    beq_iff_eq.mp edgesRaw489]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw489)

private theorem strict489 :
    4 * codeD code489 < (Fintype.card code489.Vertex - 6) * codeC code489 :=
  MostafaFinal.strict_of_compact code489 adj489 witness489 scaled489 4
    adjChecked489.symm bfsRaw489 scoresRaw489 marginRaw489

private theorem decoded489 : decodeKey 4 [18, 290, 292, 560, 819] = some code489 := by
  have hserial : serialCode code489 = [18, 290, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code489 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 290, 290, 561, 820],
  [18, 290, 290, 562, 819],
  [18, 290, 291, 560, 820],
  [18, 290, 291, 561, 819],
  [18, 290, 292, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code485, code486, code487, code488, code489] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded485, decoded486, decoded487, decoded488, decoded489]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict485
  · exact strict486
  · exact strict487
  · exact strict488
  · exact strict489

end ScoreK4From0485To0490
