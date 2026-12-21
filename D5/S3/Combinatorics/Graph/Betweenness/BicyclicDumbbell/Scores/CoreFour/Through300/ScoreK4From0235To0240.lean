/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0235To0240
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

namespace ScoreK4From0235To0240

private def code235 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 4, 1, 3].get⟩
private def adj235 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 9, 10], [1, 5], [10, 11, 13], [2, 3], [1, 7], [6, 8], [7, 9], [2, 8], [2, 4], [4, 12], [11, 13], [4, 12]]
private def witness235 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (5, 2), (8, 4), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled235 : Vector Nat 14 := #v[0, 76, 180, 78, 122, 94, 28, 34, 50, 68, 144, 22, 2, 22]
private def vertices235 : Vector code235.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code235.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code235.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code235.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code235.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code235.extra 4))⟩]
private def edges235 : List (code235.Vertex × code235.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code235.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code235.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code235.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code235.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code235.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code235.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code235.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code235.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code235.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code235.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code235.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code235.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code235.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code235.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code235.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw235 : bfsCheck 14 (adjData adj235) (witnessData witness235) = true :=
  Eq.refl true
private theorem scoresRaw235 : scoresCheck 14 4 (witnessData witness235) scaled235.toList = true :=
  Eq.refl true
private theorem marginRaw235 : marginCheck 14 (adjData adj235) scaled235.toList = true :=
  Eq.refl true
private theorem increasingRaw235 : increasing (vertices235.toList.map (vertexKey code235)) = true :=
  Eq.refl true
private theorem edgesRaw235 : ((orderedEdges code235) == edges235) = true :=
  Eq.refl true
private theorem adjRaw235 :
    ((predecessorsFrom code235 vertices235 edges235).toList == adj235.toList) = true :=
  Eq.refl true

private theorem adjChecked235 :
    (letI := codeOrder code235; indexedPredecessors code235.graph) = adj235 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code235 vertices235 increasingRaw235,
    beq_iff_eq.mp edgesRaw235]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw235)

private theorem strict235 :
    4 * codeD code235 < (Fintype.card code235.Vertex - 6) * codeC code235 :=
  MostafaFinal.strict_of_compact code235 adj235 witness235 scaled235 4
    adjChecked235.symm bfsRaw235 scoresRaw235 marginRaw235

private theorem decoded235 : decodeKey 4 [16, 290, 292, 561, 819] = some code235 := by
  have hserial : serialCode code235 = [16, 290, 292, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code235 (by decide) (by decide +kernel)

private def code236 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 5, 0, 3].get⟩
private def adj236 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 10], [1, 5], [2, 11, 13], [2, 3], [1, 7], [6, 8], [7, 9], [8, 10], [2, 9], [4, 12], [11, 13], [4, 12]]
private def witness236 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (7, 2), (7, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled236 : Vector Nat 14 := #v[0, 44, 86, 42, 61, 48, 18, 16, 22, 28, 36, 11, 1, 11]
private def vertices236 : Vector code236.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code236.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code236.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code236.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code236.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code236.extra 4))⟩]
private def edges236 : List (code236.Vertex × code236.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code236.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code236.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code236.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code236.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code236.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code236.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code236.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code236.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code236.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code236.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code236.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code236.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code236.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code236.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code236.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw236 : bfsCheck 14 (adjData adj236) (witnessData witness236) = true :=
  Eq.refl true
private theorem scoresRaw236 : scoresCheck 14 2 (witnessData witness236) scaled236.toList = true :=
  Eq.refl true
private theorem marginRaw236 : marginCheck 14 (adjData adj236) scaled236.toList = true :=
  Eq.refl true
private theorem increasingRaw236 : increasing (vertices236.toList.map (vertexKey code236)) = true :=
  Eq.refl true
private theorem edgesRaw236 : ((orderedEdges code236) == edges236) = true :=
  Eq.refl true
private theorem adjRaw236 :
    ((predecessorsFrom code236 vertices236 edges236).toList == adj236.toList) = true :=
  Eq.refl true

private theorem adjChecked236 :
    (letI := codeOrder code236; indexedPredecessors code236.graph) = adj236 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code236 vertices236 increasingRaw236,
    beq_iff_eq.mp edgesRaw236]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw236)

private theorem strict236 :
    4 * codeD code236 < (Fintype.card code236.Vertex - 6) * codeC code236 :=
  MostafaFinal.strict_of_compact code236 adj236 witness236 scaled236 2
    adjChecked236.symm bfsRaw236 scoresRaw236 marginRaw236

private theorem decoded236 : decodeKey 4 [16, 290, 293, 560, 819] = some code236 := by
  have hserial : serialCode code236 = [16, 290, 293, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code236 (by decide) (by decide +kernel)

private def code237 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 3, 3, 0, 4].get⟩
private def adj237 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [4, 6, 9], [1, 5], [2, 10, 13], [3, 6], [2, 5], [1, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness237 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 1), (6, 1), (2, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 1), (6, 1), (2, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled237 : Vector Nat 14 := #v[0, 33, 89, 24, 74, 32, 40, 24, 32, 40, 20, 2, 2, 20]
private def vertices237 : Vector code237.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code237.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code237.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code237.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code237.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code237.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code237.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code237.extra 4))⟩]
private def edges237 : List (code237.Vertex × code237.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code237.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code237.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code237.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code237.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code237.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code237.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code237.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code237.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code237.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code237.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code237.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code237.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code237.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code237.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code237.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code237.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code237.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw237 : bfsCheck 14 (adjData adj237) (witnessData witness237) = true :=
  Eq.refl true
private theorem scoresRaw237 : scoresCheck 14 2 (witnessData witness237) scaled237.toList = true :=
  Eq.refl true
private theorem marginRaw237 : marginCheck 14 (adjData adj237) scaled237.toList = true :=
  Eq.refl true
private theorem increasingRaw237 : increasing (vertices237.toList.map (vertexKey code237)) = true :=
  Eq.refl true
private theorem edgesRaw237 : ((orderedEdges code237) == edges237) = true :=
  Eq.refl true
private theorem adjRaw237 :
    ((predecessorsFrom code237 vertices237 edges237).toList == adj237.toList) = true :=
  Eq.refl true

private theorem adjChecked237 :
    (letI := codeOrder code237; indexedPredecessors code237.graph) = adj237 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code237 vertices237 increasingRaw237,
    beq_iff_eq.mp edgesRaw237]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw237)

private theorem strict237 :
    4 * codeD code237 < (Fintype.card code237.Vertex - 6) * codeC code237 :=
  MostafaFinal.strict_of_compact code237 adj237 witness237 scaled237 2
    adjChecked237.symm bfsRaw237 scoresRaw237 marginRaw237

private theorem decoded237 : decodeKey 4 [16, 291, 291, 560, 820] = some code237 := by
  have hserial : serialCode code237 = [16, 291, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code237 (by decide) (by decide +kernel)

private def code238 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 3, 3, 1, 3].get⟩
private def adj238 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [6, 9, 10], [1, 5], [10, 11, 13], [3, 6], [2, 5], [1, 8], [7, 9], [2, 8], [2, 4], [4, 12], [11, 13], [4, 12]]
private def witness238 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (7, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (6, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 2), (4, 2), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (0, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (4, 2), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (3, 1), (6, 1), (1, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (4, 2), (7, 2), (2, 2), (6, 2), (5, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 1), (6, 1), (1, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled238 : Vector Nat 14 := #v[0, 66, 178, 48, 122, 64, 80, 48, 64, 80, 144, 22, 2, 22]
private def vertices238 : Vector code238.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code238.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code238.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code238.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code238.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code238.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code238.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code238.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code238.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code238.extra 4))⟩]
private def edges238 : List (code238.Vertex × code238.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code238.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code238.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code238.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code238.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code238.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code238.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code238.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code238.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code238.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code238.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code238.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code238.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code238.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code238.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code238.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code238.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code238.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code238.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code238.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw238 : bfsCheck 14 (adjData adj238) (witnessData witness238) = true :=
  Eq.refl true
private theorem scoresRaw238 : scoresCheck 14 4 (witnessData witness238) scaled238.toList = true :=
  Eq.refl true
private theorem marginRaw238 : marginCheck 14 (adjData adj238) scaled238.toList = true :=
  Eq.refl true
private theorem increasingRaw238 : increasing (vertices238.toList.map (vertexKey code238)) = true :=
  Eq.refl true
private theorem edgesRaw238 : ((orderedEdges code238) == edges238) = true :=
  Eq.refl true
private theorem adjRaw238 :
    ((predecessorsFrom code238 vertices238 edges238).toList == adj238.toList) = true :=
  Eq.refl true

private theorem adjChecked238 :
    (letI := codeOrder code238; indexedPredecessors code238.graph) = adj238 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code238 vertices238 increasingRaw238,
    beq_iff_eq.mp edgesRaw238]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw238)

private theorem strict238 :
    4 * codeD code238 < (Fintype.card code238.Vertex - 6) * codeC code238 :=
  MostafaFinal.strict_of_compact code238 adj238 witness238 scaled238 4
    adjChecked238.symm bfsRaw238 scoresRaw238 marginRaw238

private theorem decoded238 : decodeKey 4 [16, 291, 291, 561, 819] = some code238 := by
  have hserial : serialCode code238 = [16, 291, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code238 (by decide) (by decide +kernel)

private def code239 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 3, 4, 0, 3].get⟩
private def adj239 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [4, 6, 10], [1, 5], [2, 11, 13], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [2, 9], [4, 12], [11, 13], [4, 12]]
private def witness239 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (5, 2), (4, 2), (7, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled239 : Vector Nat 14 := #v[0, 36, 84, 34, 61, 40, 46, 18, 24, 30, 36, 11, 1, 11]
private def vertices239 : Vector code239.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code239.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code239.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code239.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code239.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code239.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code239.extra 4))⟩]
private def edges239 : List (code239.Vertex × code239.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code239.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code239.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code239.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code239.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code239.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code239.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code239.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code239.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code239.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code239.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code239.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code239.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code239.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code239.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code239.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code239.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw239 : bfsCheck 14 (adjData adj239) (witnessData witness239) = true :=
  Eq.refl true
private theorem scoresRaw239 : scoresCheck 14 2 (witnessData witness239) scaled239.toList = true :=
  Eq.refl true
private theorem marginRaw239 : marginCheck 14 (adjData adj239) scaled239.toList = true :=
  Eq.refl true
private theorem increasingRaw239 : increasing (vertices239.toList.map (vertexKey code239)) = true :=
  Eq.refl true
private theorem edgesRaw239 : ((orderedEdges code239) == edges239) = true :=
  Eq.refl true
private theorem adjRaw239 :
    ((predecessorsFrom code239 vertices239 edges239).toList == adj239.toList) = true :=
  Eq.refl true

private theorem adjChecked239 :
    (letI := codeOrder code239; indexedPredecessors code239.graph) = adj239 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code239 vertices239 increasingRaw239,
    beq_iff_eq.mp edgesRaw239]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw239)

private theorem strict239 :
    4 * codeD code239 < (Fintype.card code239.Vertex - 6) * codeC code239 :=
  MostafaFinal.strict_of_compact code239 adj239 witness239 scaled239 2
    adjChecked239.symm bfsRaw239 scoresRaw239 marginRaw239

private theorem decoded239 : decodeKey 4 [16, 291, 292, 560, 819] = some code239 := by
  have hserial : serialCode code239 = [16, 291, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code239 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 290, 292, 561, 819],
  [16, 290, 293, 560, 819],
  [16, 291, 291, 560, 820],
  [16, 291, 291, 561, 819],
  [16, 291, 292, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code235, code236, code237, code238, code239] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded235, decoded236, decoded237, decoded238, decoded239]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict235
  · exact strict236
  · exact strict237
  · exact strict238
  · exact strict239

end ScoreK4From0235To0240
