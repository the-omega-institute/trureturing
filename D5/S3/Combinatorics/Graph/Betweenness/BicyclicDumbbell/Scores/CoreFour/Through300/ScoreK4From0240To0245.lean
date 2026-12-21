/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0240To0245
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

namespace ScoreK4From0240To0245

private def code240 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 0, 7].get⟩
private def adj240 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 7, 13], [2, 6], [3, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness240 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (4, 2), (7, 4), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled240 : Vector Nat 14 := #v[0, 48, 106, 166, 186, 6, 18, 78, 54, 30, 18, 30, 54, 78]
private def vertices240 : Vector code240.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code240.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code240.extra 4))⟩]
private def edges240 : List (code240.Vertex × code240.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code240.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code240.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code240.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code240.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code240.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code240.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code240.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code240.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code240.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code240.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code240.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code240.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw240 : bfsCheck 14 (adjData adj240) (witnessData witness240) = true :=
  Eq.refl true
private theorem scoresRaw240 : scoresCheck 14 4 (witnessData witness240) scaled240.toList = true :=
  Eq.refl true
private theorem marginRaw240 : marginCheck 14 (adjData adj240) scaled240.toList = true :=
  Eq.refl true
private theorem increasingRaw240 : increasing (vertices240.toList.map (vertexKey code240)) = true :=
  Eq.refl true
private theorem edgesRaw240 : ((orderedEdges code240) == edges240) = true :=
  Eq.refl true
private theorem adjRaw240 :
    ((predecessorsFrom code240 vertices240 edges240).toList == adj240.toList) = true :=
  Eq.refl true

private theorem adjChecked240 :
    (letI := codeOrder code240; indexedPredecessors code240.graph) = adj240 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code240 vertices240 increasingRaw240,
    beq_iff_eq.mp edgesRaw240]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw240)

private theorem strict240 :
    4 * codeD code240 < (Fintype.card code240.Vertex - 6) * codeC code240 :=
  MostafaFinal.strict_of_compact code240 adj240 witness240 scaled240 4
    adjChecked240.symm bfsRaw240 scoresRaw240 marginRaw240

private theorem decoded240 : decodeKey 4 [17, 288, 290, 560, 823] = some code240 := by
  have hserial : serialCode code240 = [17, 288, 290, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code240 (by decide) (by decide +kernel)

private def code241 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 1, 6].get⟩
private def adj241 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [7, 8, 13], [2, 6], [3, 5], [3, 4], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness241 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled241 : Vector Nat 14 := #v[0, 24, 53, 83, 90, 3, 9, 84, 34, 20, 6, 6, 20, 34]
private def vertices241 : Vector code241.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code241.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code241.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code241.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code241.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code241.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code241.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code241.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code241.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code241.extra 4))⟩]
private def edges241 : List (code241.Vertex × code241.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code241.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code241.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code241.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code241.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code241.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code241.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code241.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code241.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code241.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code241.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code241.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code241.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code241.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code241.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code241.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code241.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code241.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code241.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code241.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw241 : bfsCheck 14 (adjData adj241) (witnessData witness241) = true :=
  Eq.refl true
private theorem scoresRaw241 : scoresCheck 14 2 (witnessData witness241) scaled241.toList = true :=
  Eq.refl true
private theorem marginRaw241 : marginCheck 14 (adjData adj241) scaled241.toList = true :=
  Eq.refl true
private theorem increasingRaw241 : increasing (vertices241.toList.map (vertexKey code241)) = true :=
  Eq.refl true
private theorem edgesRaw241 : ((orderedEdges code241) == edges241) = true :=
  Eq.refl true
private theorem adjRaw241 :
    ((predecessorsFrom code241 vertices241 edges241).toList == adj241.toList) = true :=
  Eq.refl true

private theorem adjChecked241 :
    (letI := codeOrder code241; indexedPredecessors code241.graph) = adj241 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code241 vertices241 increasingRaw241,
    beq_iff_eq.mp edgesRaw241]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw241)

private theorem strict241 :
    4 * codeD code241 < (Fintype.card code241.Vertex - 6) * codeC code241 :=
  MostafaFinal.strict_of_compact code241 adj241 witness241 scaled241 2
    adjChecked241.symm bfsRaw241 scoresRaw241 marginRaw241

private theorem decoded241 : decodeKey 4 [17, 288, 290, 561, 822] = some code241 := by
  have hserial : serialCode code241 = [17, 288, 290, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code241 (by decide) (by decide +kernel)

private def code242 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 2, 5].get⟩
private def adj242 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [8, 9, 13], [2, 6], [3, 5], [3, 8], [4, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness242 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (7, 2), (6, 2), (3, 2), (8, 4), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled242 : Vector Nat 14 := #v[0, 48, 106, 166, 168, 6, 18, 168, 168, 56, 24, 8, 24, 56]
private def vertices242 : Vector code242.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code242.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code242.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code242.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code242.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code242.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code242.extra 4))⟩]
private def edges242 : List (code242.Vertex × code242.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code242.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code242.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code242.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code242.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code242.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code242.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code242.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code242.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code242.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code242.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code242.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code242.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code242.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code242.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code242.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code242.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw242 : bfsCheck 14 (adjData adj242) (witnessData witness242) = true :=
  Eq.refl true
private theorem scoresRaw242 : scoresCheck 14 4 (witnessData witness242) scaled242.toList = true :=
  Eq.refl true
private theorem marginRaw242 : marginCheck 14 (adjData adj242) scaled242.toList = true :=
  Eq.refl true
private theorem increasingRaw242 : increasing (vertices242.toList.map (vertexKey code242)) = true :=
  Eq.refl true
private theorem edgesRaw242 : ((orderedEdges code242) == edges242) = true :=
  Eq.refl true
private theorem adjRaw242 :
    ((predecessorsFrom code242 vertices242 edges242).toList == adj242.toList) = true :=
  Eq.refl true

private theorem adjChecked242 :
    (letI := codeOrder code242; indexedPredecessors code242.graph) = adj242 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code242 vertices242 increasingRaw242,
    beq_iff_eq.mp edgesRaw242]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw242)

private theorem strict242 :
    4 * codeD code242 < (Fintype.card code242.Vertex - 6) * codeC code242 :=
  MostafaFinal.strict_of_compact code242 adj242 witness242 scaled242 4
    adjChecked242.symm bfsRaw242 scoresRaw242 marginRaw242

private theorem decoded242 : decodeKey 4 [17, 288, 290, 562, 821] = some code242 := by
  have hserial : serialCode code242 = [17, 288, 290, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code242 (by decide) (by decide +kernel)

private def code243 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 3, 4].get⟩
private def adj243 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [9, 10, 13], [2, 6], [3, 5], [3, 8], [7, 9], [4, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness243 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled243 : Vector Nat 14 := #v[0, 24, 53, 83, 74, 3, 9, 84, 84, 80, 20, 2, 2, 20]
private def vertices243 : Vector code243.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code243.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code243.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code243.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code243.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code243.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code243.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code243.extra 4))⟩]
private def edges243 : List (code243.Vertex × code243.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code243.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code243.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code243.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code243.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code243.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code243.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code243.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code243.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code243.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code243.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code243.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code243.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code243.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code243.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code243.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code243.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code243.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw243 : bfsCheck 14 (adjData adj243) (witnessData witness243) = true :=
  Eq.refl true
private theorem scoresRaw243 : scoresCheck 14 2 (witnessData witness243) scaled243.toList = true :=
  Eq.refl true
private theorem marginRaw243 : marginCheck 14 (adjData adj243) scaled243.toList = true :=
  Eq.refl true
private theorem increasingRaw243 : increasing (vertices243.toList.map (vertexKey code243)) = true :=
  Eq.refl true
private theorem edgesRaw243 : ((orderedEdges code243) == edges243) = true :=
  Eq.refl true
private theorem adjRaw243 :
    ((predecessorsFrom code243 vertices243 edges243).toList == adj243.toList) = true :=
  Eq.refl true

private theorem adjChecked243 :
    (letI := codeOrder code243; indexedPredecessors code243.graph) = adj243 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code243 vertices243 increasingRaw243,
    beq_iff_eq.mp edgesRaw243]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw243)

private theorem strict243 :
    4 * codeD code243 < (Fintype.card code243.Vertex - 6) * codeC code243 :=
  MostafaFinal.strict_of_compact code243 adj243 witness243 scaled243 2
    adjChecked243.symm bfsRaw243 scoresRaw243 marginRaw243

private theorem decoded243 : decodeKey 4 [17, 288, 290, 563, 820] = some code243 := by
  have hserial : serialCode code243 = [17, 288, 290, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code243 (by decide) (by decide +kernel)

private def code244 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 4, 3].get⟩
private def adj244 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [10, 11, 13], [2, 6], [3, 5], [3, 8], [7, 9], [8, 10], [4, 9], [4, 12], [11, 13], [4, 12]]
private def witness244 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (8, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (0, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (7, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (6, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (8, 2), (7, 2), (2, 2), (9, 4), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled244 : Vector Nat 14 := #v[0, 48, 106, 166, 122, 6, 18, 168, 168, 160, 144, 22, 2, 22]
private def vertices244 : Vector code244.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code244.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code244.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code244.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code244.extra 4))⟩]
private def edges244 : List (code244.Vertex × code244.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code244.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code244.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code244.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code244.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code244.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code244.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code244.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code244.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code244.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code244.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code244.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code244.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code244.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code244.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw244 : bfsCheck 14 (adjData adj244) (witnessData witness244) = true :=
  Eq.refl true
private theorem scoresRaw244 : scoresCheck 14 4 (witnessData witness244) scaled244.toList = true :=
  Eq.refl true
private theorem marginRaw244 : marginCheck 14 (adjData adj244) scaled244.toList = true :=
  Eq.refl true
private theorem increasingRaw244 : increasing (vertices244.toList.map (vertexKey code244)) = true :=
  Eq.refl true
private theorem edgesRaw244 : ((orderedEdges code244) == edges244) = true :=
  Eq.refl true
private theorem adjRaw244 :
    ((predecessorsFrom code244 vertices244 edges244).toList == adj244.toList) = true :=
  Eq.refl true

private theorem adjChecked244 :
    (letI := codeOrder code244; indexedPredecessors code244.graph) = adj244 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code244 vertices244 increasingRaw244,
    beq_iff_eq.mp edgesRaw244]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw244)

private theorem strict244 :
    4 * codeD code244 < (Fintype.card code244.Vertex - 6) * codeC code244 :=
  MostafaFinal.strict_of_compact code244 adj244 witness244 scaled244 4
    adjChecked244.symm bfsRaw244 scoresRaw244 marginRaw244

private theorem decoded244 : decodeKey 4 [17, 288, 290, 564, 819] = some code244 := by
  have hserial : serialCode code244 = [17, 288, 290, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code244 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 290, 560, 823],
  [17, 288, 290, 561, 822],
  [17, 288, 290, 562, 821],
  [17, 288, 290, 563, 820],
  [17, 288, 290, 564, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code240, code241, code242, code243, code244] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded240, decoded241, decoded242, decoded243, decoded244]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict240
  · exact strict241
  · exact strict242
  · exact strict243
  · exact strict244

end ScoreK4From0240To0245
