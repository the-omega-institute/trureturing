/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0195To0200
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

namespace ScoreK4From0195To0200

private def code195 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 4, 3].get⟩
private def adj195 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 7], [10, 11, 13], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [3, 9], [3, 12], [11, 13], [3, 12]]
private def witness195 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (7, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (2, 1), (7, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (2, 2), (9, 2), (9, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled195 : Vector Nat 14 := #v[0, 42, 84, 61, 4, 2, 18, 84, 84, 80, 72, 11, 1, 11]
private def vertices195 : Vector code195.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code195.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code195.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code195.extra 4))⟩]
private def edges195 : List (code195.Vertex × code195.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code195.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code195.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code195.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code195.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code195.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code195.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code195.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code195.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code195.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw195 : bfsCheck 14 (adjData adj195) (witnessData witness195) = true :=
  Eq.refl true
private theorem scoresRaw195 : scoresCheck 14 2 (witnessData witness195) scaled195.toList = true :=
  Eq.refl true
private theorem marginRaw195 : marginCheck 14 (adjData adj195) scaled195.toList = true :=
  Eq.refl true
private theorem increasingRaw195 : increasing (vertices195.toList.map (vertexKey code195)) = true :=
  Eq.refl true
private theorem edgesRaw195 : ((orderedEdges code195) == edges195) = true :=
  Eq.refl true
private theorem adjRaw195 :
    ((predecessorsFrom code195 vertices195 edges195).toList == adj195.toList) = true :=
  Eq.refl true

private theorem adjChecked195 :
    (letI := codeOrder code195; indexedPredecessors code195.graph) = adj195 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code195 vertices195 increasingRaw195,
    beq_iff_eq.mp edgesRaw195]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw195)

private theorem strict195 :
    4 * codeD code195 < (Fintype.card code195.Vertex - 6) * codeC code195 :=
  MostafaFinal.strict_of_compact code195 adj195 witness195 scaled195 2
    adjChecked195.symm bfsRaw195 scoresRaw195 marginRaw195

private theorem decoded195 : decodeKey 4 [16, 288, 291, 564, 819] = some code195 := by
  have hserial : serialCode code195 = [16, 288, 291, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code195 (by decide) (by decide +kernel)

private def code196 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 0, 6].get⟩
private def adj196 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 8, 13], [1, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness196 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled196 : Vector Nat 14 := #v[0, 49, 91, 90, 14, 5, 11, 26, 34, 20, 6, 6, 20, 34]
private def vertices196 : Vector code196.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code196.extra 4))⟩]
private def edges196 : List (code196.Vertex × code196.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code196.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code196.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code196.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code196.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw196 : bfsCheck 14 (adjData adj196) (witnessData witness196) = true :=
  Eq.refl true
private theorem scoresRaw196 : scoresCheck 14 2 (witnessData witness196) scaled196.toList = true :=
  Eq.refl true
private theorem marginRaw196 : marginCheck 14 (adjData adj196) scaled196.toList = true :=
  Eq.refl true
private theorem increasingRaw196 : increasing (vertices196.toList.map (vertexKey code196)) = true :=
  Eq.refl true
private theorem edgesRaw196 : ((orderedEdges code196) == edges196) = true :=
  Eq.refl true
private theorem adjRaw196 :
    ((predecessorsFrom code196 vertices196 edges196).toList == adj196.toList) = true :=
  Eq.refl true

private theorem adjChecked196 :
    (letI := codeOrder code196; indexedPredecessors code196.graph) = adj196 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code196 vertices196 increasingRaw196,
    beq_iff_eq.mp edgesRaw196]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw196)

private theorem strict196 :
    4 * codeD code196 < (Fintype.card code196.Vertex - 6) * codeC code196 :=
  MostafaFinal.strict_of_compact code196 adj196 witness196 scaled196 2
    adjChecked196.symm bfsRaw196 scoresRaw196 marginRaw196

private theorem decoded196 : decodeKey 4 [16, 288, 292, 560, 822] = some code196 := by
  have hserial : serialCode code196 = [16, 288, 292, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code196 (by decide) (by decide +kernel)

private def code197 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 1, 5].get⟩
private def adj197 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 8], [8, 9, 13], [1, 5], [4, 6], [5, 7], [2, 6], [2, 3], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness197 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (7, 2), (8, 4), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled197 : Vector Nat 14 := #v[0, 98, 182, 168, 28, 10, 22, 52, 168, 56, 24, 8, 24, 56]
private def vertices197 : Vector code197.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code197.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code197.extra 4))⟩]
private def edges197 : List (code197.Vertex × code197.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code197.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code197.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code197.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code197.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code197.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code197.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code197.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw197 : bfsCheck 14 (adjData adj197) (witnessData witness197) = true :=
  Eq.refl true
private theorem scoresRaw197 : scoresCheck 14 4 (witnessData witness197) scaled197.toList = true :=
  Eq.refl true
private theorem marginRaw197 : marginCheck 14 (adjData adj197) scaled197.toList = true :=
  Eq.refl true
private theorem increasingRaw197 : increasing (vertices197.toList.map (vertexKey code197)) = true :=
  Eq.refl true
private theorem edgesRaw197 : ((orderedEdges code197) == edges197) = true :=
  Eq.refl true
private theorem adjRaw197 :
    ((predecessorsFrom code197 vertices197 edges197).toList == adj197.toList) = true :=
  Eq.refl true

private theorem adjChecked197 :
    (letI := codeOrder code197; indexedPredecessors code197.graph) = adj197 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code197 vertices197 increasingRaw197,
    beq_iff_eq.mp edgesRaw197]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw197)

private theorem strict197 :
    4 * codeD code197 < (Fintype.card code197.Vertex - 6) * codeC code197 :=
  MostafaFinal.strict_of_compact code197 adj197 witness197 scaled197 4
    adjChecked197.symm bfsRaw197 scoresRaw197 marginRaw197

private theorem decoded197 : decodeKey 4 [16, 288, 292, 561, 821] = some code197 := by
  have hserial : serialCode code197 = [16, 288, 292, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code197 (by decide) (by decide +kernel)

private def code198 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 2, 4].get⟩
private def adj198 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 8], [9, 10, 13], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [3, 8], [3, 11], [10, 12], [11, 13], [3, 12]]
private def witness198 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 2), (3, 2), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled198 : Vector Nat 14 := #v[0, 49, 91, 74, 14, 5, 11, 26, 84, 80, 20, 2, 2, 20]
private def vertices198 : Vector code198.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code198.extra 4))⟩]
private def edges198 : List (code198.Vertex × code198.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code198.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code198.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code198.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code198.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code198.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code198.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code198.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code198.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code198.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code198.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw198 : bfsCheck 14 (adjData adj198) (witnessData witness198) = true :=
  Eq.refl true
private theorem scoresRaw198 : scoresCheck 14 2 (witnessData witness198) scaled198.toList = true :=
  Eq.refl true
private theorem marginRaw198 : marginCheck 14 (adjData adj198) scaled198.toList = true :=
  Eq.refl true
private theorem increasingRaw198 : increasing (vertices198.toList.map (vertexKey code198)) = true :=
  Eq.refl true
private theorem edgesRaw198 : ((orderedEdges code198) == edges198) = true :=
  Eq.refl true
private theorem adjRaw198 :
    ((predecessorsFrom code198 vertices198 edges198).toList == adj198.toList) = true :=
  Eq.refl true

private theorem adjChecked198 :
    (letI := codeOrder code198; indexedPredecessors code198.graph) = adj198 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code198 vertices198 increasingRaw198,
    beq_iff_eq.mp edgesRaw198]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw198)

private theorem strict198 :
    4 * codeD code198 < (Fintype.card code198.Vertex - 6) * codeC code198 :=
  MostafaFinal.strict_of_compact code198 adj198 witness198 scaled198 2
    adjChecked198.symm bfsRaw198 scoresRaw198 marginRaw198

private theorem decoded198 : decodeKey 4 [16, 288, 292, 562, 820] = some code198 := by
  have hserial : serialCode code198 = [16, 288, 292, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code198 (by decide) (by decide +kernel)

private def code199 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 3, 3].get⟩
private def adj199 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 8], [10, 11, 13], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [8, 10], [3, 9], [3, 12], [11, 13], [3, 12]]
private def witness199 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (3, 2), (7, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(4, 2), (3, 2), (2, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (8, 2), (9, 4), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled199 : Vector Nat 14 := #v[0, 98, 182, 122, 28, 10, 22, 52, 168, 160, 144, 22, 2, 22]
private def vertices199 : Vector code199.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code199.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code199.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code199.extra 4))⟩]
private def edges199 : List (code199.Vertex × code199.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code199.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code199.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code199.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code199.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code199.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code199.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code199.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code199.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code199.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code199.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code199.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code199.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code199.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw199 : bfsCheck 14 (adjData adj199) (witnessData witness199) = true :=
  Eq.refl true
private theorem scoresRaw199 : scoresCheck 14 4 (witnessData witness199) scaled199.toList = true :=
  Eq.refl true
private theorem marginRaw199 : marginCheck 14 (adjData adj199) scaled199.toList = true :=
  Eq.refl true
private theorem increasingRaw199 : increasing (vertices199.toList.map (vertexKey code199)) = true :=
  Eq.refl true
private theorem edgesRaw199 : ((orderedEdges code199) == edges199) = true :=
  Eq.refl true
private theorem adjRaw199 :
    ((predecessorsFrom code199 vertices199 edges199).toList == adj199.toList) = true :=
  Eq.refl true

private theorem adjChecked199 :
    (letI := codeOrder code199; indexedPredecessors code199.graph) = adj199 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code199 vertices199 increasingRaw199,
    beq_iff_eq.mp edgesRaw199]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw199)

private theorem strict199 :
    4 * codeD code199 < (Fintype.card code199.Vertex - 6) * codeC code199 :=
  MostafaFinal.strict_of_compact code199 adj199 witness199 scaled199 4
    adjChecked199.symm bfsRaw199 scoresRaw199 marginRaw199

private theorem decoded199 : decodeKey 4 [16, 288, 292, 563, 819] = some code199 := by
  have hserial : serialCode code199 = [16, 288, 292, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code199 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 291, 564, 819],
  [16, 288, 292, 560, 822],
  [16, 288, 292, 561, 821],
  [16, 288, 292, 562, 820],
  [16, 288, 292, 563, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code195, code196, code197, code198, code199] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded195, decoded196, decoded197, decoded198, decoded199]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict195
  · exact strict196
  · exact strict197
  · exact strict198
  · exact strict199

end ScoreK4From0195To0200
