/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0450To0455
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

namespace ScoreK4From0450To0455

private def code450 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 5, 0, 3].get⟩
private def adj450 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 11], [2, 6], [3, 12, 14], [3, 4], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10], [5, 13], [12, 14], [5, 13]]
private def witness450 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (7, 2), (7, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled450 : Vector Nat 15 := #v[0, 26, 68, 96, 56, 67, 60, 24, 20, 24, 28, 36, 12, 1, 12]
private def vertices450 : Vector code450.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code450.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code450.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code450.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code450.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code450.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code450.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code450.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code450.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code450.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code450.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code450.extra 4))⟩]
private def edges450 : List (code450.Vertex × code450.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code450.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code450.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code450.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code450.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code450.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code450.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code450.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code450.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code450.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code450.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code450.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code450.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code450.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code450.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code450.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code450.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code450.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code450.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code450.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code450.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code450.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code450.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw450 : bfsCheck 15 (adjData adj450) (witnessData witness450) = true :=
  Eq.refl true
private theorem scoresRaw450 : scoresCheck 15 2 (witnessData witness450) scaled450.toList = true :=
  Eq.refl true
private theorem marginRaw450 : marginCheck 15 (adjData adj450) scaled450.toList = true :=
  Eq.refl true
private theorem increasingRaw450 : increasing (vertices450.toList.map (vertexKey code450)) = true :=
  Eq.refl true
private theorem edgesRaw450 : ((orderedEdges code450) == edges450) = true :=
  Eq.refl true
private theorem adjRaw450 :
    ((predecessorsFrom code450 vertices450 edges450).toList == adj450.toList) = true :=
  Eq.refl true

private theorem adjChecked450 :
    (letI := codeOrder code450; indexedPredecessors code450.graph) = adj450 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code450 vertices450 increasingRaw450,
    beq_iff_eq.mp edgesRaw450]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw450)

private theorem strict450 :
    4 * codeD code450 < (Fintype.card code450.Vertex - 6) * codeC code450 :=
  MostafaFinal.strict_of_compact code450 adj450 witness450 scaled450 2
    adjChecked450.symm bfsRaw450 scoresRaw450 marginRaw450

private theorem decoded450 : decodeKey 4 [17, 290, 293, 560, 819] = some code450 := by
  have hserial : serialCode code450 = [17, 290, 293, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code450 (by decide) (by decide +kernel)

private def code451 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 3, 3, 0, 4].get⟩
private def adj451 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 10], [2, 6], [3, 11, 14], [4, 7], [3, 6], [2, 9], [8, 10], [3, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness451 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 2), (3, 1), (7, 2), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 2), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(6, 2), (5, 2), (4, 2), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (3, 1), (6, 1), (2, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (3, 1), (6, 1), (2, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled451 : Vector Nat 15 := #v[0, 26, 57, 99, 34, 82, 40, 46, 34, 40, 46, 22, 2, 2, 22]
private def vertices451 : Vector code451.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code451.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code451.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code451.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code451.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code451.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code451.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code451.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code451.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code451.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code451.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code451.extra 4))⟩]
private def edges451 : List (code451.Vertex × code451.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code451.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code451.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code451.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code451.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code451.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code451.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code451.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code451.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code451.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code451.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code451.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code451.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code451.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code451.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code451.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code451.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code451.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code451.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code451.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code451.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code451.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code451.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw451 : bfsCheck 15 (adjData adj451) (witnessData witness451) = true :=
  Eq.refl true
private theorem scoresRaw451 : scoresCheck 15 2 (witnessData witness451) scaled451.toList = true :=
  Eq.refl true
private theorem marginRaw451 : marginCheck 15 (adjData adj451) scaled451.toList = true :=
  Eq.refl true
private theorem increasingRaw451 : increasing (vertices451.toList.map (vertexKey code451)) = true :=
  Eq.refl true
private theorem edgesRaw451 : ((orderedEdges code451) == edges451) = true :=
  Eq.refl true
private theorem adjRaw451 :
    ((predecessorsFrom code451 vertices451 edges451).toList == adj451.toList) = true :=
  Eq.refl true

private theorem adjChecked451 :
    (letI := codeOrder code451; indexedPredecessors code451.graph) = adj451 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code451 vertices451 increasingRaw451,
    beq_iff_eq.mp edgesRaw451]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw451)

private theorem strict451 :
    4 * codeD code451 < (Fintype.card code451.Vertex - 6) * codeC code451 :=
  MostafaFinal.strict_of_compact code451 adj451 witness451 scaled451 2
    adjChecked451.symm bfsRaw451 scoresRaw451 marginRaw451

private theorem decoded451 : decodeKey 4 [17, 291, 291, 560, 820] = some code451 := by
  have hserial : serialCode code451 = [17, 291, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code451 (by decide) (by decide +kernel)

private def code452 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 3, 3, 1, 3].get⟩
private def adj452 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [7, 10, 11], [2, 6], [11, 12, 14], [4, 7], [3, 6], [2, 9], [8, 10], [3, 9], [3, 5], [5, 13], [12, 14], [5, 13]]
private def witness452 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 2), (3, 1), (8, 2), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (7, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 2), (1, 1), (6, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(6, 2), (5, 2), (4, 2), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 1), (5, 1), (0, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 2), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (3, 1), (6, 1), (1, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (8, 4), (4, 2), (7, 2), (2, 2), (6, 2), (5, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (7, 2), (3, 1), (6, 1), (1, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled452 : Vector Nat 15 := #v[0, 52, 114, 198, 68, 134, 80, 92, 68, 80, 92, 160, 24, 2, 24]
private def vertices452 : Vector code452.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code452.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code452.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code452.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code452.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code452.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code452.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code452.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code452.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code452.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code452.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code452.extra 4))⟩]
private def edges452 : List (code452.Vertex × code452.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code452.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code452.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code452.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code452.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code452.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code452.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code452.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code452.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code452.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code452.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code452.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code452.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code452.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code452.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code452.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code452.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code452.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code452.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code452.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code452.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code452.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code452.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw452 : bfsCheck 15 (adjData adj452) (witnessData witness452) = true :=
  Eq.refl true
private theorem scoresRaw452 : scoresCheck 15 4 (witnessData witness452) scaled452.toList = true :=
  Eq.refl true
private theorem marginRaw452 : marginCheck 15 (adjData adj452) scaled452.toList = true :=
  Eq.refl true
private theorem increasingRaw452 : increasing (vertices452.toList.map (vertexKey code452)) = true :=
  Eq.refl true
private theorem edgesRaw452 : ((orderedEdges code452) == edges452) = true :=
  Eq.refl true
private theorem adjRaw452 :
    ((predecessorsFrom code452 vertices452 edges452).toList == adj452.toList) = true :=
  Eq.refl true

private theorem adjChecked452 :
    (letI := codeOrder code452; indexedPredecessors code452.graph) = adj452 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code452 vertices452 increasingRaw452,
    beq_iff_eq.mp edgesRaw452]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw452)

private theorem strict452 :
    4 * codeD code452 < (Fintype.card code452.Vertex - 6) * codeC code452 :=
  MostafaFinal.strict_of_compact code452 adj452 witness452 scaled452 4
    adjChecked452.symm bfsRaw452 scoresRaw452 marginRaw452

private theorem decoded452 : decodeKey 4 [17, 291, 291, 561, 819] = some code452 := by
  have hserial : serialCode code452 = [17, 291, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code452 (by decide) (by decide +kernel)

private def code453 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 3, 4, 0, 3].get⟩
private def adj453 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 11], [2, 6], [3, 12, 14], [4, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10], [5, 13], [12, 14], [5, 13]]
private def witness453 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (5, 2), (4, 2), (7, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled453 : Vector Nat 15 := #v[0, 26, 60, 92, 48, 67, 52, 56, 24, 28, 32, 36, 12, 1, 12]
private def vertices453 : Vector code453.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code453.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code453.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code453.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code453.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code453.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code453.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code453.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code453.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code453.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code453.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code453.extra 4))⟩]
private def edges453 : List (code453.Vertex × code453.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code453.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code453.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code453.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code453.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code453.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code453.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code453.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code453.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code453.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code453.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code453.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code453.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code453.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code453.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code453.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code453.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code453.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code453.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code453.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code453.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code453.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code453.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw453 : bfsCheck 15 (adjData adj453) (witnessData witness453) = true :=
  Eq.refl true
private theorem scoresRaw453 : scoresCheck 15 2 (witnessData witness453) scaled453.toList = true :=
  Eq.refl true
private theorem marginRaw453 : marginCheck 15 (adjData adj453) scaled453.toList = true :=
  Eq.refl true
private theorem increasingRaw453 : increasing (vertices453.toList.map (vertexKey code453)) = true :=
  Eq.refl true
private theorem edgesRaw453 : ((orderedEdges code453) == edges453) = true :=
  Eq.refl true
private theorem adjRaw453 :
    ((predecessorsFrom code453 vertices453 edges453).toList == adj453.toList) = true :=
  Eq.refl true

private theorem adjChecked453 :
    (letI := codeOrder code453; indexedPredecessors code453.graph) = adj453 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code453 vertices453 increasingRaw453,
    beq_iff_eq.mp edgesRaw453]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw453)

private theorem strict453 :
    4 * codeD code453 < (Fintype.card code453.Vertex - 6) * codeC code453 :=
  MostafaFinal.strict_of_compact code453 adj453 witness453 scaled453 2
    adjChecked453.symm bfsRaw453 scoresRaw453 marginRaw453

private theorem decoded453 : decodeKey 4 [17, 291, 292, 560, 819] = some code453 := by
  have hserial : serialCode code453 = [17, 291, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code453 (by decide) (by decide +kernel)

private def code454 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 0, 7].get⟩
private def adj454 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 8, 14], [2, 7], [4, 6], [5, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness454 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (4, 2), (7, 4), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled454 : Vector Nat 15 := #v[0, 52, 150, 96, 200, 214, 8, 18, 88, 60, 32, 18, 32, 60, 88]
private def vertices454 : Vector code454.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code454.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code454.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code454.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code454.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code454.extra 4))⟩]
private def edges454 : List (code454.Vertex × code454.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code454.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code454.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code454.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code454.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code454.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code454.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code454.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code454.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code454.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code454.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code454.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code454.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code454.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code454.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code454.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code454.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw454 : bfsCheck 15 (adjData adj454) (witnessData witness454) = true :=
  Eq.refl true
private theorem scoresRaw454 : scoresCheck 15 4 (witnessData witness454) scaled454.toList = true :=
  Eq.refl true
private theorem marginRaw454 : marginCheck 15 (adjData adj454) scaled454.toList = true :=
  Eq.refl true
private theorem increasingRaw454 : increasing (vertices454.toList.map (vertexKey code454)) = true :=
  Eq.refl true
private theorem edgesRaw454 : ((orderedEdges code454) == edges454) = true :=
  Eq.refl true
private theorem adjRaw454 :
    ((predecessorsFrom code454 vertices454 edges454).toList == adj454.toList) = true :=
  Eq.refl true

private theorem adjChecked454 :
    (letI := codeOrder code454; indexedPredecessors code454.graph) = adj454 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code454 vertices454 increasingRaw454,
    beq_iff_eq.mp edgesRaw454]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw454)

private theorem strict454 :
    4 * codeD code454 < (Fintype.card code454.Vertex - 6) * codeC code454 :=
  MostafaFinal.strict_of_compact code454 adj454 witness454 scaled454 4
    adjChecked454.symm bfsRaw454 scoresRaw454 marginRaw454

private theorem decoded454 : decodeKey 4 [18, 288, 290, 560, 823] = some code454 := by
  have hserial : serialCode code454 = [18, 288, 290, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code454 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 290, 293, 560, 819],
  [17, 291, 291, 560, 820],
  [17, 291, 291, 561, 819],
  [17, 291, 292, 560, 819],
  [18, 288, 290, 560, 823]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code450, code451, code452, code453, code454] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded450, decoded451, decoded452, decoded453, decoded454]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict450
  · exact strict451
  · exact strict452
  · exact strict453
  · exact strict454

end ScoreK4From0450To0455
