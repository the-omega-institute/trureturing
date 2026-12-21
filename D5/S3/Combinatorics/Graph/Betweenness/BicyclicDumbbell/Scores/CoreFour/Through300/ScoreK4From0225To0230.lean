/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0225To0230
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

namespace ScoreK4From0225To0230

private def code225 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 5, 1, 3].get⟩
private def adj225 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 9, 10], [1, 2], [9, 11, 13], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [2, 8], [4, 12], [11, 13], [4, 12]]
private def witness225 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 2), (8, 4), (7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled225 : Vector Nat 14 := #v[0, 96, 184, 98, 122, 38, 24, 30, 48, 144, 70, 22, 2, 22]
private def vertices225 : Vector code225.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code225.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code225.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code225.extra 4))⟩]
private def edges225 : List (code225.Vertex × code225.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code225.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code225.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code225.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code225.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code225.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code225.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw225 : bfsCheck 14 (adjData adj225) (witnessData witness225) = true :=
  Eq.refl true
private theorem scoresRaw225 : scoresCheck 14 4 (witnessData witness225) scaled225.toList = true :=
  Eq.refl true
private theorem marginRaw225 : marginCheck 14 (adjData adj225) scaled225.toList = true :=
  Eq.refl true
private theorem increasingRaw225 : increasing (vertices225.toList.map (vertexKey code225)) = true :=
  Eq.refl true
private theorem edgesRaw225 : ((orderedEdges code225) == edges225) = true :=
  Eq.refl true
private theorem adjRaw225 :
    ((predecessorsFrom code225 vertices225 edges225).toList == adj225.toList) = true :=
  Eq.refl true

private theorem adjChecked225 :
    (letI := codeOrder code225; indexedPredecessors code225.graph) = adj225 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code225 vertices225 increasingRaw225,
    beq_iff_eq.mp edgesRaw225]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw225)

private theorem strict225 :
    4 * codeD code225 < (Fintype.card code225.Vertex - 6) * codeC code225 :=
  MostafaFinal.strict_of_compact code225 adj225 witness225 scaled225 4
    adjChecked225.symm bfsRaw225 scoresRaw225 marginRaw225

private theorem decoded225 : decodeKey 4 [16, 289, 293, 561, 819] = some code225 := by
  have hserial : serialCode code225 = [16, 289, 293, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code225 (by decide) (by decide +kernel)

private def code226 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 6, 0, 3].get⟩
private def adj226 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 13], [1, 2], [2, 10, 12], [1, 6], [5, 7], [6, 8], [7, 9], [8, 13], [4, 11], [10, 12], [4, 11], [2, 9]]
private def witness226 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]
private def scaled226 : Vector Nat 14 := #v[0, 52, 88, 50, 61, 26, 16, 14, 20, 28, 11, 1, 11, 38]
private def vertices226 : Vector code226.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code226.extra 2))⟩]
private def edges226 : List (code226.Vertex × code226.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code226.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code226.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code226.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw226 : bfsCheck 14 (adjData adj226) (witnessData witness226) = true :=
  Eq.refl true
private theorem scoresRaw226 : scoresCheck 14 2 (witnessData witness226) scaled226.toList = true :=
  Eq.refl true
private theorem marginRaw226 : marginCheck 14 (adjData adj226) scaled226.toList = true :=
  Eq.refl true
private theorem increasingRaw226 : increasing (vertices226.toList.map (vertexKey code226)) = true :=
  Eq.refl true
private theorem edgesRaw226 : ((orderedEdges code226) == edges226) = true :=
  Eq.refl true
private theorem adjRaw226 :
    ((predecessorsFrom code226 vertices226 edges226).toList == adj226.toList) = true :=
  Eq.refl true

private theorem adjChecked226 :
    (letI := codeOrder code226; indexedPredecessors code226.graph) = adj226 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code226 vertices226 increasingRaw226,
    beq_iff_eq.mp edgesRaw226]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw226)

private theorem strict226 :
    4 * codeD code226 < (Fintype.card code226.Vertex - 6) * codeC code226 :=
  MostafaFinal.strict_of_compact code226 adj226 witness226 scaled226 2
    adjChecked226.symm bfsRaw226 scoresRaw226 marginRaw226

private theorem decoded226 : decodeKey 4 [16, 289, 294, 560, 819] = some code226 := by
  have hserial : serialCode code226 = [16, 289, 294, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code226 (by decide) (by decide +kernel)

private def code227 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 0, 6].get⟩
private def adj227 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 7], [1, 5], [2, 8, 13], [2, 3], [1, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness227 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (3, 1), (5, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (3, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled227 : Vector Nat 14 := #v[0, 28, 88, 21, 90, 33, 21, 33, 34, 20, 6, 6, 20, 34]
private def vertices227 : Vector code227.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code227.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code227.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code227.extra 4))⟩]
private def edges227 : List (code227.Vertex × code227.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code227.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code227.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code227.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code227.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw227 : bfsCheck 14 (adjData adj227) (witnessData witness227) = true :=
  Eq.refl true
private theorem scoresRaw227 : scoresCheck 14 2 (witnessData witness227) scaled227.toList = true :=
  Eq.refl true
private theorem marginRaw227 : marginCheck 14 (adjData adj227) scaled227.toList = true :=
  Eq.refl true
private theorem increasingRaw227 : increasing (vertices227.toList.map (vertexKey code227)) = true :=
  Eq.refl true
private theorem edgesRaw227 : ((orderedEdges code227) == edges227) = true :=
  Eq.refl true
private theorem adjRaw227 :
    ((predecessorsFrom code227 vertices227 edges227).toList == adj227.toList) = true :=
  Eq.refl true

private theorem adjChecked227 :
    (letI := codeOrder code227; indexedPredecessors code227.graph) = adj227 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code227 vertices227 increasingRaw227,
    beq_iff_eq.mp edgesRaw227]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw227)

private theorem strict227 :
    4 * codeD code227 < (Fintype.card code227.Vertex - 6) * codeC code227 :=
  MostafaFinal.strict_of_compact code227 adj227 witness227 scaled227 2
    adjChecked227.symm bfsRaw227 scoresRaw227 marginRaw227

private theorem decoded227 : decodeKey 4 [16, 290, 290, 560, 822] = some code227 := by
  have hserial : serialCode code227 = [16, 290, 290, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code227 (by decide) (by decide +kernel)

private def code228 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 1, 5].get⟩
private def adj228 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [8, 9, 13], [2, 3], [1, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness228 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (5, 2), (7, 2), (3, 2), (6, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled228 : Vector Nat 14 := #v[0, 56, 176, 42, 168, 66, 42, 66, 168, 56, 24, 8, 24, 56]
private def vertices228 : Vector code228.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code228.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code228.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code228.extra 4))⟩]
private def edges228 : List (code228.Vertex × code228.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code228.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code228.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code228.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code228.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code228.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code228.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code228.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code228.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code228.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code228.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw228 : bfsCheck 14 (adjData adj228) (witnessData witness228) = true :=
  Eq.refl true
private theorem scoresRaw228 : scoresCheck 14 4 (witnessData witness228) scaled228.toList = true :=
  Eq.refl true
private theorem marginRaw228 : marginCheck 14 (adjData adj228) scaled228.toList = true :=
  Eq.refl true
private theorem increasingRaw228 : increasing (vertices228.toList.map (vertexKey code228)) = true :=
  Eq.refl true
private theorem edgesRaw228 : ((orderedEdges code228) == edges228) = true :=
  Eq.refl true
private theorem adjRaw228 :
    ((predecessorsFrom code228 vertices228 edges228).toList == adj228.toList) = true :=
  Eq.refl true

private theorem adjChecked228 :
    (letI := codeOrder code228; indexedPredecessors code228.graph) = adj228 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code228 vertices228 increasingRaw228,
    beq_iff_eq.mp edgesRaw228]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw228)

private theorem strict228 :
    4 * codeD code228 < (Fintype.card code228.Vertex - 6) * codeC code228 :=
  MostafaFinal.strict_of_compact code228 adj228 witness228 scaled228 4
    adjChecked228.symm bfsRaw228 scoresRaw228 marginRaw228

private theorem decoded228 : decodeKey 4 [16, 290, 290, 561, 821] = some code228 := by
  have hserial : serialCode code228 = [16, 290, 290, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code228 (by decide) (by decide +kernel)

private def code229 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 2, 4].get⟩
private def adj229 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [9, 10, 13], [2, 3], [1, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness229 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (7, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (6, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (0, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (2, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (2, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled229 : Vector Nat 14 := #v[0, 28, 88, 21, 74, 33, 21, 33, 84, 80, 20, 2, 2, 20]
private def vertices229 : Vector code229.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code229.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code229.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code229.extra 4))⟩]
private def edges229 : List (code229.Vertex × code229.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code229.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code229.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code229.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code229.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code229.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code229.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code229.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code229.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw229 : bfsCheck 14 (adjData adj229) (witnessData witness229) = true :=
  Eq.refl true
private theorem scoresRaw229 : scoresCheck 14 2 (witnessData witness229) scaled229.toList = true :=
  Eq.refl true
private theorem marginRaw229 : marginCheck 14 (adjData adj229) scaled229.toList = true :=
  Eq.refl true
private theorem increasingRaw229 : increasing (vertices229.toList.map (vertexKey code229)) = true :=
  Eq.refl true
private theorem edgesRaw229 : ((orderedEdges code229) == edges229) = true :=
  Eq.refl true
private theorem adjRaw229 :
    ((predecessorsFrom code229 vertices229 edges229).toList == adj229.toList) = true :=
  Eq.refl true

private theorem adjChecked229 :
    (letI := codeOrder code229; indexedPredecessors code229.graph) = adj229 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code229 vertices229 increasingRaw229,
    beq_iff_eq.mp edgesRaw229]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw229)

private theorem strict229 :
    4 * codeD code229 < (Fintype.card code229.Vertex - 6) * codeC code229 :=
  MostafaFinal.strict_of_compact code229 adj229 witness229 scaled229 2
    adjChecked229.symm bfsRaw229 scoresRaw229 marginRaw229

private theorem decoded229 : decodeKey 4 [16, 290, 290, 562, 820] = some code229 := by
  have hserial : serialCode code229 = [16, 290, 290, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code229 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 293, 561, 819],
  [16, 289, 294, 560, 819],
  [16, 290, 290, 560, 822],
  [16, 290, 290, 561, 821],
  [16, 290, 290, 562, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code225, code226, code227, code228, code229] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded225, decoded226, decoded227, decoded228, decoded229]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict225
  · exact strict226
  · exact strict227
  · exact strict228
  · exact strict229

end ScoreK4From0225To0230
