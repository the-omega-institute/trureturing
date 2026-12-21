/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0220To0225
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

namespace ScoreK4From0220To0225

private def code220 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 3, 3].get⟩
private def adj220 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [10, 11, 13], [1, 6], [5, 7], [2, 6], [2, 9], [8, 10], [4, 9], [4, 12], [11, 13], [4, 12]]
private def witness220 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (7, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (2, 2), (9, 4), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled220 : Vector Nat 14 := #v[0, 70, 178, 84, 122, 14, 24, 50, 168, 160, 144, 22, 2, 22]
private def vertices220 : Vector code220.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code220.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code220.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code220.extra 4))⟩]
private def edges220 : List (code220.Vertex × code220.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code220.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code220.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code220.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code220.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code220.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code220.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code220.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw220 : bfsCheck 14 (adjData adj220) (witnessData witness220) = true :=
  Eq.refl true
private theorem scoresRaw220 : scoresCheck 14 4 (witnessData witness220) scaled220.toList = true :=
  Eq.refl true
private theorem marginRaw220 : marginCheck 14 (adjData adj220) scaled220.toList = true :=
  Eq.refl true
private theorem increasingRaw220 : increasing (vertices220.toList.map (vertexKey code220)) = true :=
  Eq.refl true
private theorem edgesRaw220 : ((orderedEdges code220) == edges220) = true :=
  Eq.refl true
private theorem adjRaw220 :
    ((predecessorsFrom code220 vertices220 edges220).toList == adj220.toList) = true :=
  Eq.refl true

private theorem adjChecked220 :
    (letI := codeOrder code220; indexedPredecessors code220.graph) = adj220 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code220 vertices220 increasingRaw220,
    beq_iff_eq.mp edgesRaw220]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw220)

private theorem strict220 :
    4 * codeD code220 < (Fintype.card code220.Vertex - 6) * codeC code220 :=
  MostafaFinal.strict_of_compact code220 adj220 witness220 scaled220 4
    adjChecked220.symm bfsRaw220 scoresRaw220 marginRaw220

private theorem decoded220 : decodeKey 4 [16, 289, 291, 563, 819] = some code220 := by
  have hserial : serialCode code220 = [16, 289, 291, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code220 (by decide) (by decide +kernel)

private def code221 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 0, 5].get⟩
private def adj221 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 9, 13], [1, 6], [5, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness221 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (7, 2), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled221 : Vector Nat 14 := #v[0, 42, 92, 46, 84, 10, 8, 18, 30, 28, 12, 4, 12, 28]
private def vertices221 : Vector code221.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code221.extra 4))⟩]
private def edges221 : List (code221.Vertex × code221.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code221.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code221.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code221.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code221.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code221.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code221.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code221.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code221.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code221.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw221 : bfsCheck 14 (adjData adj221) (witnessData witness221) = true :=
  Eq.refl true
private theorem scoresRaw221 : scoresCheck 14 2 (witnessData witness221) scaled221.toList = true :=
  Eq.refl true
private theorem marginRaw221 : marginCheck 14 (adjData adj221) scaled221.toList = true :=
  Eq.refl true
private theorem increasingRaw221 : increasing (vertices221.toList.map (vertexKey code221)) = true :=
  Eq.refl true
private theorem edgesRaw221 : ((orderedEdges code221) == edges221) = true :=
  Eq.refl true
private theorem adjRaw221 :
    ((predecessorsFrom code221 vertices221 edges221).toList == adj221.toList) = true :=
  Eq.refl true

private theorem adjChecked221 :
    (letI := codeOrder code221; indexedPredecessors code221.graph) = adj221 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code221 vertices221 increasingRaw221,
    beq_iff_eq.mp edgesRaw221]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw221)

private theorem strict221 :
    4 * codeD code221 < (Fintype.card code221.Vertex - 6) * codeC code221 :=
  MostafaFinal.strict_of_compact code221 adj221 witness221 scaled221 2
    adjChecked221.symm bfsRaw221 scoresRaw221 marginRaw221

private theorem decoded221 : decodeKey 4 [16, 289, 292, 560, 821] = some code221 := by
  have hserial : serialCode code221 = [16, 289, 292, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code221 (by decide) (by decide +kernel)

private def code222 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 1, 4].get⟩
private def adj222 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [9, 10, 13], [1, 6], [5, 7], [6, 8], [2, 7], [2, 4], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness222 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled222 : Vector Nat 14 := #v[0, 21, 46, 23, 37, 5, 4, 9, 15, 40, 10, 1, 1, 10]
private def vertices222 : Vector code222.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code222.extra 4))⟩]
private def edges222 : List (code222.Vertex × code222.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code222.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code222.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code222.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code222.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code222.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code222.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code222.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw222 : bfsCheck 14 (adjData adj222) (witnessData witness222) = true :=
  Eq.refl true
private theorem scoresRaw222 : scoresCheck 14 1 (witnessData witness222) scaled222.toList = true :=
  Eq.refl true
private theorem marginRaw222 : marginCheck 14 (adjData adj222) scaled222.toList = true :=
  Eq.refl true
private theorem increasingRaw222 : increasing (vertices222.toList.map (vertexKey code222)) = true :=
  Eq.refl true
private theorem edgesRaw222 : ((orderedEdges code222) == edges222) = true :=
  Eq.refl true
private theorem adjRaw222 :
    ((predecessorsFrom code222 vertices222 edges222).toList == adj222.toList) = true :=
  Eq.refl true

private theorem adjChecked222 :
    (letI := codeOrder code222; indexedPredecessors code222.graph) = adj222 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code222 vertices222 increasingRaw222,
    beq_iff_eq.mp edgesRaw222]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw222)

private theorem strict222 :
    4 * codeD code222 < (Fintype.card code222.Vertex - 6) * codeC code222 :=
  MostafaFinal.strict_of_compact code222 adj222 witness222 scaled222 1
    adjChecked222.symm bfsRaw222 scoresRaw222 marginRaw222

private theorem decoded222 : decodeKey 4 [16, 289, 292, 561, 820] = some code222 := by
  have hserial : serialCode code222 = [16, 289, 292, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code222 (by decide) (by decide +kernel)

private def code223 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 2, 3].get⟩
private def adj223 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [10, 11, 13], [1, 6], [5, 7], [6, 8], [2, 7], [2, 10], [4, 9], [4, 12], [11, 13], [4, 12]]
private def witness223 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (8, 2), (8, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled223 : Vector Nat 14 := #v[0, 42, 92, 46, 61, 10, 8, 18, 30, 80, 72, 11, 1, 11]
private def vertices223 : Vector code223.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code223.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code223.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code223.extra 4))⟩]
private def edges223 : List (code223.Vertex × code223.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code223.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code223.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code223.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code223.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code223.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code223.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code223.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code223.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code223.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code223.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw223 : bfsCheck 14 (adjData adj223) (witnessData witness223) = true :=
  Eq.refl true
private theorem scoresRaw223 : scoresCheck 14 2 (witnessData witness223) scaled223.toList = true :=
  Eq.refl true
private theorem marginRaw223 : marginCheck 14 (adjData adj223) scaled223.toList = true :=
  Eq.refl true
private theorem increasingRaw223 : increasing (vertices223.toList.map (vertexKey code223)) = true :=
  Eq.refl true
private theorem edgesRaw223 : ((orderedEdges code223) == edges223) = true :=
  Eq.refl true
private theorem adjRaw223 :
    ((predecessorsFrom code223 vertices223 edges223).toList == adj223.toList) = true :=
  Eq.refl true

private theorem adjChecked223 :
    (letI := codeOrder code223; indexedPredecessors code223.graph) = adj223 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code223 vertices223 increasingRaw223,
    beq_iff_eq.mp edgesRaw223]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw223)

private theorem strict223 :
    4 * codeD code223 < (Fintype.card code223.Vertex - 6) * codeC code223 :=
  MostafaFinal.strict_of_compact code223 adj223 witness223 scaled223 2
    adjChecked223.symm bfsRaw223 scoresRaw223 marginRaw223

private theorem decoded223 : decodeKey 4 [16, 289, 292, 562, 819] = some code223 := by
  have hserial : serialCode code223 = [16, 289, 292, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code223 (by decide) (by decide +kernel)

private def code224 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 5, 0, 4].get⟩
private def adj224 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 10, 13], [1, 6], [5, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness224 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled224 : Vector Nat 14 := #v[0, 48, 92, 49, 74, 19, 12, 15, 24, 35, 20, 2, 2, 20]
private def vertices224 : Vector code224.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code224.extra 4))⟩]
private def edges224 : List (code224.Vertex × code224.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code224.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code224.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code224.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code224.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code224.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code224.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code224.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code224.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code224.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw224 : bfsCheck 14 (adjData adj224) (witnessData witness224) = true :=
  Eq.refl true
private theorem scoresRaw224 : scoresCheck 14 2 (witnessData witness224) scaled224.toList = true :=
  Eq.refl true
private theorem marginRaw224 : marginCheck 14 (adjData adj224) scaled224.toList = true :=
  Eq.refl true
private theorem increasingRaw224 : increasing (vertices224.toList.map (vertexKey code224)) = true :=
  Eq.refl true
private theorem edgesRaw224 : ((orderedEdges code224) == edges224) = true :=
  Eq.refl true
private theorem adjRaw224 :
    ((predecessorsFrom code224 vertices224 edges224).toList == adj224.toList) = true :=
  Eq.refl true

private theorem adjChecked224 :
    (letI := codeOrder code224; indexedPredecessors code224.graph) = adj224 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code224 vertices224 increasingRaw224,
    beq_iff_eq.mp edgesRaw224]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw224)

private theorem strict224 :
    4 * codeD code224 < (Fintype.card code224.Vertex - 6) * codeC code224 :=
  MostafaFinal.strict_of_compact code224 adj224 witness224 scaled224 2
    adjChecked224.symm bfsRaw224 scoresRaw224 marginRaw224

private theorem decoded224 : decodeKey 4 [16, 289, 293, 560, 820] = some code224 := by
  have hserial : serialCode code224 = [16, 289, 293, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code224 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 291, 563, 819],
  [16, 289, 292, 560, 821],
  [16, 289, 292, 561, 820],
  [16, 289, 292, 562, 819],
  [16, 289, 293, 560, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code220, code221, code222, code223, code224] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded220, decoded221, decoded222, decoded223, decoded224]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict220
  · exact strict221
  · exact strict222
  · exact strict223
  · exact strict224

end ScoreK4From0220To0225
