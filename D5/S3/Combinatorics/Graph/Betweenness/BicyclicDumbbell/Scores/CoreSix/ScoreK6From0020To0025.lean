/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0020To0025
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for five six-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK6From0020To0025

private def code20 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 1, 0, 0, 1, 1].get⟩
private def adj20 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 7], [1, 2], [5, 6, 7], [4, 8, 9], [4, 8, 9], [2, 4], [5, 6], [5, 6]]
private def witness20 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 2)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 2)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (2, 3), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 3), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 2)], #v[(5, 2), (6, 2), (4, 2), (5, 2), (2, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 2)], #v[(5, 2), (6, 2), (4, 2), (5, 2), (2, 2), (1, 1), (1, 1), (3, 2), (2, 2), (0, 1)]]
private def scaled20 : Vector Nat 10 := #v[0, 0, 120, 48, 122, 39, 39, 120, 2, 2]
private def vertices20 : Vector code20.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code20.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code20.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code20.extra 6))⟩]
private def edges20 : List (code20.Vertex × code20.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code20.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code20.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code20.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code20.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code20.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code20.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw20 : bfsCheck 10 (adjData adj20) (witnessData witness20) = true :=
  Eq.refl true
private theorem scoresRaw20 : scoresCheck 10 6 (witnessData witness20) scaled20.toList = true :=
  Eq.refl true
private theorem marginRaw20 : marginCheck 10 (adjData adj20) scaled20.toList = true :=
  Eq.refl true
private theorem increasingRaw20 : increasing (vertices20.toList.map (vertexKey code20)) = true :=
  Eq.refl true
private theorem edgesRaw20 : ((orderedEdges code20) == edges20) = true :=
  Eq.refl true
private theorem adjRaw20 :
    ((predecessorsFrom code20 vertices20 edges20).toList == adj20.toList) = true :=
  Eq.refl true

private theorem adjChecked20 :
    (letI := codeOrder code20; indexedPredecessors code20.graph) = adj20 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code20 vertices20 increasingRaw20,
    beq_iff_eq.mp edgesRaw20]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw20)

private theorem strict20 :
    4 * codeD code20 < (Fintype.card code20.Vertex - 6) * codeC code20 :=
  MostafaFinal.strict_of_compact code20 adj20 witness20 scaled20 6
    adjChecked20.symm bfsRaw20 scoresRaw20 marginRaw20

private theorem decoded20 : decodeKey 6 [32, 289, 561, 832, 848, 1105, 1105] = some code20 := by
  have hserial : serialCode code20 = [32, 289, 561, 832, 848, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code20 (by decide) (by decide +kernel)

private def code21 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 2, 0, 0, 0, 0, 2].get⟩
private def adj21 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 5], [2, 6, 7], [2, 3], [4, 7, 8], [4, 6, 9], [6, 9], [7, 8]]
private def witness21 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(4, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (0, 1), (1, 1)], #v[(4, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (1, 1), (0, 1)]]
private def scaled21 : Vector Nat 10 := #v[0, 0, 46, 16, 40, 28, 13, 13, 1, 1]
private def vertices21 : Vector code21.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code21.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code21.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code21.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code21.extra 6))⟩]
private def edges21 : List (code21.Vertex × code21.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code21.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code21.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code21.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code21.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code21.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code21.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code21.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code21.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw21 : bfsCheck 10 (adjData adj21) (witnessData witness21) = true :=
  Eq.refl true
private theorem scoresRaw21 : scoresCheck 10 2 (witnessData witness21) scaled21.toList = true :=
  Eq.refl true
private theorem marginRaw21 : marginCheck 10 (adjData adj21) scaled21.toList = true :=
  Eq.refl true
private theorem increasingRaw21 : increasing (vertices21.toList.map (vertexKey code21)) = true :=
  Eq.refl true
private theorem edgesRaw21 : ((orderedEdges code21) == edges21) = true :=
  Eq.refl true
private theorem adjRaw21 :
    ((predecessorsFrom code21 vertices21 edges21).toList == adj21.toList) = true :=
  Eq.refl true

private theorem adjChecked21 :
    (letI := codeOrder code21; indexedPredecessors code21.graph) = adj21 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code21 vertices21 increasingRaw21,
    beq_iff_eq.mp edgesRaw21]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw21)

private theorem strict21 :
    4 * codeD code21 < (Fintype.card code21.Vertex - 6) * codeC code21 :=
  MostafaFinal.strict_of_compact code21 adj21 witness21 scaled21 2
    adjChecked21.symm bfsRaw21 scoresRaw21 marginRaw21

private theorem decoded21 : decodeKey 6 [32, 290, 560, 832, 848, 1104, 1106] = some code21 := by
  have hserial : serialCode code21 = [32, 290, 560, 832, 848, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code21 (by decide) (by decide +kernel)

private def code22 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 2, 0, 0, 0, 1, 1].get⟩
private def adj22 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 5], [2, 6, 7], [2, 3], [4, 8, 9], [4, 8, 9], [6, 7], [6, 7]]
private def witness22 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (6, 2), (6, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (5, 2), (5, 2)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (4, 2), (4, 2)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 3), (1, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 3), (0, 1), (1, 1), (1, 1)], #v[(4, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (0, 1), (2, 2)], #v[(4, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (2, 2), (0, 1)]]
private def scaled22 : Vector Nat 10 := #v[0, 0, 138, 48, 122, 84, 39, 39, 2, 2]
private def vertices22 : Vector code22.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code22.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code22.extra 6))⟩]
private def edges22 : List (code22.Vertex × code22.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code22.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code22.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code22.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code22.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code22.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw22 : bfsCheck 10 (adjData adj22) (witnessData witness22) = true :=
  Eq.refl true
private theorem scoresRaw22 : scoresCheck 10 6 (witnessData witness22) scaled22.toList = true :=
  Eq.refl true
private theorem marginRaw22 : marginCheck 10 (adjData adj22) scaled22.toList = true :=
  Eq.refl true
private theorem increasingRaw22 : increasing (vertices22.toList.map (vertexKey code22)) = true :=
  Eq.refl true
private theorem edgesRaw22 : ((orderedEdges code22) == edges22) = true :=
  Eq.refl true
private theorem adjRaw22 :
    ((predecessorsFrom code22 vertices22 edges22).toList == adj22.toList) = true :=
  Eq.refl true

private theorem adjChecked22 :
    (letI := codeOrder code22; indexedPredecessors code22.graph) = adj22 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code22 vertices22 increasingRaw22,
    beq_iff_eq.mp edgesRaw22]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw22)

private theorem strict22 :
    4 * codeD code22 < (Fintype.card code22.Vertex - 6) * codeC code22 :=
  MostafaFinal.strict_of_compact code22 adj22 witness22 scaled22 6
    adjChecked22.symm bfsRaw22 scoresRaw22 marginRaw22

private theorem decoded22 : decodeKey 6 [32, 290, 560, 832, 848, 1105, 1105] = some code22 := by
  have hserial : serialCode code22 = [32, 290, 560, 832, 848, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code22 (by decide) (by decide +kernel)

private def code23 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[1, 1, 0, 0, 0, 0, 2].get⟩
private def adj23 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 4, 5], [2, 3], [3, 6, 7], [5, 7, 8], [5, 6, 9], [6, 9], [7, 8]]
private def witness23 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1)]]
private def scaled23 : Vector Nat 10 := #v[0, 16, 0, 48, 16, 40, 13, 13, 1, 1]
private def vertices23 : Vector code23.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code23.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code23.extra 6))⟩]
private def edges23 : List (code23.Vertex × code23.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code23.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code23.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code23.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code23.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw23 : bfsCheck 10 (adjData adj23) (witnessData witness23) = true :=
  Eq.refl true
private theorem scoresRaw23 : scoresCheck 10 2 (witnessData witness23) scaled23.toList = true :=
  Eq.refl true
private theorem marginRaw23 : marginCheck 10 (adjData adj23) scaled23.toList = true :=
  Eq.refl true
private theorem increasingRaw23 : increasing (vertices23.toList.map (vertexKey code23)) = true :=
  Eq.refl true
private theorem edgesRaw23 : ((orderedEdges code23) == edges23) = true :=
  Eq.refl true
private theorem adjRaw23 :
    ((predecessorsFrom code23 vertices23 edges23).toList == adj23.toList) = true :=
  Eq.refl true

private theorem adjChecked23 :
    (letI := codeOrder code23; indexedPredecessors code23.graph) = adj23 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code23 vertices23 increasingRaw23,
    beq_iff_eq.mp edgesRaw23]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw23)

private theorem strict23 :
    4 * codeD code23 < (Fintype.card code23.Vertex - 6) * codeC code23 :=
  MostafaFinal.strict_of_compact code23 adj23 witness23 scaled23 2
    adjChecked23.symm bfsRaw23 scoresRaw23 marginRaw23

private theorem decoded23 : decodeKey 6 [33, 289, 560, 832, 848, 1104, 1106] = some code23 := by
  have hserial : serialCode code23 = [33, 289, 560, 832, 848, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code23 (by decide) (by decide +kernel)

private def code24 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[1, 1, 0, 0, 0, 1, 1].get⟩
private def adj24 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 4, 5], [2, 3], [3, 6, 7], [5, 8, 9], [5, 8, 9], [6, 7], [6, 7]]
private def witness24 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 3), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 3), (0, 1), (1, 1), (1, 1)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (1, 1), (2, 2), (0, 1)]]
private def scaled24 : Vector Nat 10 := #v[0, 48, 0, 144, 48, 122, 39, 39, 2, 2]
private def vertices24 : Vector code24.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code24.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code24.extra 6))⟩]
private def edges24 : List (code24.Vertex × code24.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code24.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code24.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code24.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code24.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw24 : bfsCheck 10 (adjData adj24) (witnessData witness24) = true :=
  Eq.refl true
private theorem scoresRaw24 : scoresCheck 10 6 (witnessData witness24) scaled24.toList = true :=
  Eq.refl true
private theorem marginRaw24 : marginCheck 10 (adjData adj24) scaled24.toList = true :=
  Eq.refl true
private theorem increasingRaw24 : increasing (vertices24.toList.map (vertexKey code24)) = true :=
  Eq.refl true
private theorem edgesRaw24 : ((orderedEdges code24) == edges24) = true :=
  Eq.refl true
private theorem adjRaw24 :
    ((predecessorsFrom code24 vertices24 edges24).toList == adj24.toList) = true :=
  Eq.refl true

private theorem adjChecked24 :
    (letI := codeOrder code24; indexedPredecessors code24.graph) = adj24 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code24 vertices24 increasingRaw24,
    beq_iff_eq.mp edgesRaw24]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw24)

private theorem strict24 :
    4 * codeD code24 < (Fintype.card code24.Vertex - 6) * codeC code24 :=
  MostafaFinal.strict_of_compact code24 adj24 witness24 scaled24 6
    adjChecked24.symm bfsRaw24 scoresRaw24 marginRaw24

private theorem decoded24 : decodeKey 6 [33, 289, 560, 832, 848, 1105, 1105] = some code24 := by
  have hserial : serialCode code24 = [33, 289, 560, 832, 848, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code24 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 289, 561, 832, 848, 1105, 1105],
  [32, 290, 560, 832, 848, 1104, 1106],
  [32, 290, 560, 832, 848, 1105, 1105],
  [33, 289, 560, 832, 848, 1104, 1106],
  [33, 289, 560, 832, 848, 1105, 1105]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code20, code21, code22, code23, code24] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded20, decoded21, decoded22, decoded23, decoded24]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict20
  · exact strict21
  · exact strict22
  · exact strict23
  · exact strict24

end ScoreK6From0020To0025
