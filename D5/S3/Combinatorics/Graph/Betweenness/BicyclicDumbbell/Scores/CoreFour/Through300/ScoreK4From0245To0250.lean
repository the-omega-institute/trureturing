/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0245To0250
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

namespace ScoreK4From0245To0250

private def code245 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 0, 6].get⟩
private def adj245 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 8, 13], [2, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness245 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled245 : Vector Nat 14 := #v[0, 12, 30, 45, 45, 3, 1, 8, 17, 10, 3, 3, 10, 17]
private def vertices245 : Vector code245.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code245.extra 4))⟩]
private def edges245 : List (code245.Vertex × code245.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code245.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code245.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw245 : bfsCheck 14 (adjData adj245) (witnessData witness245) = true :=
  Eq.refl true
private theorem scoresRaw245 : scoresCheck 14 1 (witnessData witness245) scaled245.toList = true :=
  Eq.refl true
private theorem marginRaw245 : marginCheck 14 (adjData adj245) scaled245.toList = true :=
  Eq.refl true
private theorem increasingRaw245 : increasing (vertices245.toList.map (vertexKey code245)) = true :=
  Eq.refl true
private theorem edgesRaw245 : ((orderedEdges code245) == edges245) = true :=
  Eq.refl true
private theorem adjRaw245 :
    ((predecessorsFrom code245 vertices245 edges245).toList == adj245.toList) = true :=
  Eq.refl true

private theorem adjChecked245 :
    (letI := codeOrder code245; indexedPredecessors code245.graph) = adj245 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code245 vertices245 increasingRaw245,
    beq_iff_eq.mp edgesRaw245]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw245)

private theorem strict245 :
    4 * codeD code245 < (Fintype.card code245.Vertex - 6) * codeC code245 :=
  MostafaFinal.strict_of_compact code245 adj245 witness245 scaled245 1
    adjChecked245.symm bfsRaw245 scoresRaw245 marginRaw245

private theorem decoded245 : decodeKey 4 [17, 288, 291, 560, 822] = some code245 := by
  have hserial : serialCode code245 = [17, 288, 291, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code245 (by decide) (by decide +kernel)

private def code246 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 1, 5].get⟩
private def adj246 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [8, 9, 13], [2, 6], [5, 7], [3, 6], [3, 4], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness246 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (3, 2), (7, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled246 : Vector Nat 14 := #v[0, 24, 60, 90, 84, 6, 2, 16, 84, 28, 12, 4, 12, 28]
private def vertices246 : Vector code246.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code246.extra 4))⟩]
private def edges246 : List (code246.Vertex × code246.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code246.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code246.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code246.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code246.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code246.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code246.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw246 : bfsCheck 14 (adjData adj246) (witnessData witness246) = true :=
  Eq.refl true
private theorem scoresRaw246 : scoresCheck 14 2 (witnessData witness246) scaled246.toList = true :=
  Eq.refl true
private theorem marginRaw246 : marginCheck 14 (adjData adj246) scaled246.toList = true :=
  Eq.refl true
private theorem increasingRaw246 : increasing (vertices246.toList.map (vertexKey code246)) = true :=
  Eq.refl true
private theorem edgesRaw246 : ((orderedEdges code246) == edges246) = true :=
  Eq.refl true
private theorem adjRaw246 :
    ((predecessorsFrom code246 vertices246 edges246).toList == adj246.toList) = true :=
  Eq.refl true

private theorem adjChecked246 :
    (letI := codeOrder code246; indexedPredecessors code246.graph) = adj246 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code246 vertices246 increasingRaw246,
    beq_iff_eq.mp edgesRaw246]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw246)

private theorem strict246 :
    4 * codeD code246 < (Fintype.card code246.Vertex - 6) * codeC code246 :=
  MostafaFinal.strict_of_compact code246 adj246 witness246 scaled246 2
    adjChecked246.symm bfsRaw246 scoresRaw246 marginRaw246

private theorem decoded246 : decodeKey 4 [17, 288, 291, 561, 821] = some code246 := by
  have hserial : serialCode code246 = [17, 288, 291, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code246 (by decide) (by decide +kernel)

private def code247 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 2, 4].get⟩
private def adj247 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [9, 10, 13], [2, 6], [5, 7], [3, 6], [3, 9], [4, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness247 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled247 : Vector Nat 14 := #v[0, 12, 30, 45, 37, 3, 1, 8, 42, 40, 10, 1, 1, 10]
private def vertices247 : Vector code247.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code247.extra 4))⟩]
private def edges247 : List (code247.Vertex × code247.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code247.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code247.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code247.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code247.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code247.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code247.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw247 : bfsCheck 14 (adjData adj247) (witnessData witness247) = true :=
  Eq.refl true
private theorem scoresRaw247 : scoresCheck 14 1 (witnessData witness247) scaled247.toList = true :=
  Eq.refl true
private theorem marginRaw247 : marginCheck 14 (adjData adj247) scaled247.toList = true :=
  Eq.refl true
private theorem increasingRaw247 : increasing (vertices247.toList.map (vertexKey code247)) = true :=
  Eq.refl true
private theorem edgesRaw247 : ((orderedEdges code247) == edges247) = true :=
  Eq.refl true
private theorem adjRaw247 :
    ((predecessorsFrom code247 vertices247 edges247).toList == adj247.toList) = true :=
  Eq.refl true

private theorem adjChecked247 :
    (letI := codeOrder code247; indexedPredecessors code247.graph) = adj247 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code247 vertices247 increasingRaw247,
    beq_iff_eq.mp edgesRaw247]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw247)

private theorem strict247 :
    4 * codeD code247 < (Fintype.card code247.Vertex - 6) * codeC code247 :=
  MostafaFinal.strict_of_compact code247 adj247 witness247 scaled247 1
    adjChecked247.symm bfsRaw247 scoresRaw247 marginRaw247

private theorem decoded247 : decodeKey 4 [17, 288, 291, 562, 820] = some code247 := by
  have hserial : serialCode code247 = [17, 288, 291, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code247 (by decide) (by decide +kernel)

private def code248 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 3, 3].get⟩
private def adj248 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [10, 11, 13], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [4, 9], [4, 12], [11, 13], [4, 12]]
private def witness248 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (6, 2), (2, 2), (8, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled248 : Vector Nat 14 := #v[0, 24, 60, 90, 61, 6, 2, 16, 84, 80, 72, 11, 1, 11]
private def vertices248 : Vector code248.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code248.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code248.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code248.extra 4))⟩]
private def edges248 : List (code248.Vertex × code248.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code248.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code248.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code248.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code248.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code248.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code248.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code248.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code248.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code248.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw248 : bfsCheck 14 (adjData adj248) (witnessData witness248) = true :=
  Eq.refl true
private theorem scoresRaw248 : scoresCheck 14 2 (witnessData witness248) scaled248.toList = true :=
  Eq.refl true
private theorem marginRaw248 : marginCheck 14 (adjData adj248) scaled248.toList = true :=
  Eq.refl true
private theorem increasingRaw248 : increasing (vertices248.toList.map (vertexKey code248)) = true :=
  Eq.refl true
private theorem edgesRaw248 : ((orderedEdges code248) == edges248) = true :=
  Eq.refl true
private theorem adjRaw248 :
    ((predecessorsFrom code248 vertices248 edges248).toList == adj248.toList) = true :=
  Eq.refl true

private theorem adjChecked248 :
    (letI := codeOrder code248; indexedPredecessors code248.graph) = adj248 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code248 vertices248 increasingRaw248,
    beq_iff_eq.mp edgesRaw248]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw248)

private theorem strict248 :
    4 * codeD code248 < (Fintype.card code248.Vertex - 6) * codeC code248 :=
  MostafaFinal.strict_of_compact code248 adj248 witness248 scaled248 2
    adjChecked248.symm bfsRaw248 scoresRaw248 marginRaw248

private theorem decoded248 : decodeKey 4 [17, 288, 291, 563, 819] = some code248 := by
  have hserial : serialCode code248 = [17, 288, 291, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code248 (by decide) (by decide +kernel)

private def code249 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 0, 5].get⟩
private def adj249 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 9, 13], [2, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness249 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled249 : Vector Nat 14 := #v[0, 48, 132, 188, 168, 32, 12, 20, 48, 56, 24, 8, 24, 56]
private def vertices249 : Vector code249.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code249.extra 4))⟩]
private def edges249 : List (code249.Vertex × code249.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code249.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code249.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code249.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code249.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code249.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code249.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code249.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code249.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw249 : bfsCheck 14 (adjData adj249) (witnessData witness249) = true :=
  Eq.refl true
private theorem scoresRaw249 : scoresCheck 14 4 (witnessData witness249) scaled249.toList = true :=
  Eq.refl true
private theorem marginRaw249 : marginCheck 14 (adjData adj249) scaled249.toList = true :=
  Eq.refl true
private theorem increasingRaw249 : increasing (vertices249.toList.map (vertexKey code249)) = true :=
  Eq.refl true
private theorem edgesRaw249 : ((orderedEdges code249) == edges249) = true :=
  Eq.refl true
private theorem adjRaw249 :
    ((predecessorsFrom code249 vertices249 edges249).toList == adj249.toList) = true :=
  Eq.refl true

private theorem adjChecked249 :
    (letI := codeOrder code249; indexedPredecessors code249.graph) = adj249 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code249 vertices249 increasingRaw249,
    beq_iff_eq.mp edgesRaw249]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw249)

private theorem strict249 :
    4 * codeD code249 < (Fintype.card code249.Vertex - 6) * codeC code249 :=
  MostafaFinal.strict_of_compact code249 adj249 witness249 scaled249 4
    adjChecked249.symm bfsRaw249 scoresRaw249 marginRaw249

private theorem decoded249 : decodeKey 4 [17, 288, 292, 560, 821] = some code249 := by
  have hserial : serialCode code249 = [17, 288, 292, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code249 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 291, 560, 822],
  [17, 288, 291, 561, 821],
  [17, 288, 291, 562, 820],
  [17, 288, 291, 563, 819],
  [17, 288, 292, 560, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code245, code246, code247, code248, code249] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded245, decoded246, decoded247, decoded248, decoded249]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict245
  · exact strict246
  · exact strict247
  · exact strict248
  · exact strict249

end ScoreK4From0245To0250
