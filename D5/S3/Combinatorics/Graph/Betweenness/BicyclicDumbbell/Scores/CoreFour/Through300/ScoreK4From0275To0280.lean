/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0275To0280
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

namespace ScoreK4From0275To0280

private def code275 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 4, 0, 3].get⟩
private def adj275 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 10], [2, 6], [3, 11, 13], [3, 4], [2, 8], [7, 9], [8, 10], [3, 9], [5, 12], [11, 13], [5, 12]]
private def witness275 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (7, 4), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled275 : Vector Nat 14 := #v[0, 48, 114, 166, 94, 122, 102, 38, 38, 46, 58, 22, 2, 22]
private def vertices275 : Vector code275.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code275.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code275.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code275.extra 4))⟩]
private def edges275 : List (code275.Vertex × code275.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code275.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code275.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code275.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code275.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code275.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code275.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code275.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code275.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code275.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code275.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw275 : bfsCheck 14 (adjData adj275) (witnessData witness275) = true :=
  Eq.refl true
private theorem scoresRaw275 : scoresCheck 14 4 (witnessData witness275) scaled275.toList = true :=
  Eq.refl true
private theorem marginRaw275 : marginCheck 14 (adjData adj275) scaled275.toList = true :=
  Eq.refl true
private theorem increasingRaw275 : increasing (vertices275.toList.map (vertexKey code275)) = true :=
  Eq.refl true
private theorem edgesRaw275 : ((orderedEdges code275) == edges275) = true :=
  Eq.refl true
private theorem adjRaw275 :
    ((predecessorsFrom code275 vertices275 edges275).toList == adj275.toList) = true :=
  Eq.refl true

private theorem adjChecked275 :
    (letI := codeOrder code275; indexedPredecessors code275.graph) = adj275 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code275 vertices275 increasingRaw275,
    beq_iff_eq.mp edgesRaw275]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw275)

private theorem strict275 :
    4 * codeD code275 < (Fintype.card code275.Vertex - 6) * codeC code275 :=
  MostafaFinal.strict_of_compact code275 adj275 witness275 scaled275 4
    adjChecked275.symm bfsRaw275 scoresRaw275 marginRaw275

private theorem decoded275 : decodeKey 4 [17, 290, 292, 560, 819] = some code275 := by
  have hserial : serialCode code275 = [17, 290, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code275 (by decide) (by decide +kernel)

private def code276 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 3, 3, 0, 3].get⟩
private def adj276 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 10], [2, 6], [3, 11, 13], [4, 7], [3, 6], [2, 9], [8, 10], [3, 9], [5, 12], [11, 13], [5, 12]]
private def witness276 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 2), (3, 1), (7, 2), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 2), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(6, 2), (5, 2), (4, 2), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (7, 4), (3, 2), (6, 2), (2, 2), (5, 2), (4, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled276 : Vector Nat 14 := #v[0, 48, 106, 162, 62, 122, 70, 78, 62, 70, 78, 22, 2, 22]
private def vertices276 : Vector code276.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code276.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code276.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code276.extra 4))⟩]
private def edges276 : List (code276.Vertex × code276.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code276.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code276.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code276.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code276.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code276.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code276.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code276.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code276.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code276.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw276 : bfsCheck 14 (adjData adj276) (witnessData witness276) = true :=
  Eq.refl true
private theorem scoresRaw276 : scoresCheck 14 4 (witnessData witness276) scaled276.toList = true :=
  Eq.refl true
private theorem marginRaw276 : marginCheck 14 (adjData adj276) scaled276.toList = true :=
  Eq.refl true
private theorem increasingRaw276 : increasing (vertices276.toList.map (vertexKey code276)) = true :=
  Eq.refl true
private theorem edgesRaw276 : ((orderedEdges code276) == edges276) = true :=
  Eq.refl true
private theorem adjRaw276 :
    ((predecessorsFrom code276 vertices276 edges276).toList == adj276.toList) = true :=
  Eq.refl true

private theorem adjChecked276 :
    (letI := codeOrder code276; indexedPredecessors code276.graph) = adj276 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code276 vertices276 increasingRaw276,
    beq_iff_eq.mp edgesRaw276]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw276)

private theorem strict276 :
    4 * codeD code276 < (Fintype.card code276.Vertex - 6) * codeC code276 :=
  MostafaFinal.strict_of_compact code276 adj276 witness276 scaled276 4
    adjChecked276.symm bfsRaw276 scoresRaw276 marginRaw276

private theorem decoded276 : decodeKey 4 [17, 291, 291, 560, 819] = some code276 := by
  have hserial : serialCode code276 = [17, 291, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code276 (by decide) (by decide +kernel)

private def code277 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 0, 6].get⟩
private def adj277 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 8, 13], [2, 7], [4, 6], [5, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness277 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (3, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled277 : Vector Nat 14 := #v[0, 24, 68, 44, 88, 90, 4, 8, 34, 20, 6, 6, 20, 34]
private def vertices277 : Vector code277.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code277.extra 4))⟩]
private def edges277 : List (code277.Vertex × code277.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code277.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw277 : bfsCheck 14 (adjData adj277) (witnessData witness277) = true :=
  Eq.refl true
private theorem scoresRaw277 : scoresCheck 14 2 (witnessData witness277) scaled277.toList = true :=
  Eq.refl true
private theorem marginRaw277 : marginCheck 14 (adjData adj277) scaled277.toList = true :=
  Eq.refl true
private theorem increasingRaw277 : increasing (vertices277.toList.map (vertexKey code277)) = true :=
  Eq.refl true
private theorem edgesRaw277 : ((orderedEdges code277) == edges277) = true :=
  Eq.refl true
private theorem adjRaw277 :
    ((predecessorsFrom code277 vertices277 edges277).toList == adj277.toList) = true :=
  Eq.refl true

private theorem adjChecked277 :
    (letI := codeOrder code277; indexedPredecessors code277.graph) = adj277 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code277 vertices277 increasingRaw277,
    beq_iff_eq.mp edgesRaw277]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw277)

private theorem strict277 :
    4 * codeD code277 < (Fintype.card code277.Vertex - 6) * codeC code277 :=
  MostafaFinal.strict_of_compact code277 adj277 witness277 scaled277 2
    adjChecked277.symm bfsRaw277 scoresRaw277 marginRaw277

private theorem decoded277 : decodeKey 4 [18, 288, 290, 560, 822] = some code277 := by
  have hserial : serialCode code277 = [18, 288, 290, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code277 (by decide) (by decide +kernel)

private def code278 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 1, 5].get⟩
private def adj278 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [8, 9, 13], [2, 7], [4, 6], [4, 5], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness278 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (3, 2), (7, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled278 : Vector Nat 14 := #v[0, 48, 136, 88, 176, 168, 8, 16, 168, 56, 24, 8, 24, 56]
private def vertices278 : Vector code278.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code278.extra 4))⟩]
private def edges278 : List (code278.Vertex × code278.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code278.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code278.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code278.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code278.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code278.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw278 : bfsCheck 14 (adjData adj278) (witnessData witness278) = true :=
  Eq.refl true
private theorem scoresRaw278 : scoresCheck 14 4 (witnessData witness278) scaled278.toList = true :=
  Eq.refl true
private theorem marginRaw278 : marginCheck 14 (adjData adj278) scaled278.toList = true :=
  Eq.refl true
private theorem increasingRaw278 : increasing (vertices278.toList.map (vertexKey code278)) = true :=
  Eq.refl true
private theorem edgesRaw278 : ((orderedEdges code278) == edges278) = true :=
  Eq.refl true
private theorem adjRaw278 :
    ((predecessorsFrom code278 vertices278 edges278).toList == adj278.toList) = true :=
  Eq.refl true

private theorem adjChecked278 :
    (letI := codeOrder code278; indexedPredecessors code278.graph) = adj278 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code278 vertices278 increasingRaw278,
    beq_iff_eq.mp edgesRaw278]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw278)

private theorem strict278 :
    4 * codeD code278 < (Fintype.card code278.Vertex - 6) * codeC code278 :=
  MostafaFinal.strict_of_compact code278 adj278 witness278 scaled278 4
    adjChecked278.symm bfsRaw278 scoresRaw278 marginRaw278

private theorem decoded278 : decodeKey 4 [18, 288, 290, 561, 821] = some code278 := by
  have hserial : serialCode code278 = [18, 288, 290, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code278 (by decide) (by decide +kernel)

private def code279 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 2, 4].get⟩
private def adj279 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [9, 10, 13], [2, 7], [4, 6], [4, 9], [5, 8], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness279 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled279 : Vector Nat 14 := #v[0, 24, 68, 44, 88, 74, 4, 8, 84, 80, 20, 2, 2, 20]
private def vertices279 : Vector code279.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code279.extra 4))⟩]
private def edges279 : List (code279.Vertex × code279.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code279.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code279.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code279.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code279.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code279.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw279 : bfsCheck 14 (adjData adj279) (witnessData witness279) = true :=
  Eq.refl true
private theorem scoresRaw279 : scoresCheck 14 2 (witnessData witness279) scaled279.toList = true :=
  Eq.refl true
private theorem marginRaw279 : marginCheck 14 (adjData adj279) scaled279.toList = true :=
  Eq.refl true
private theorem increasingRaw279 : increasing (vertices279.toList.map (vertexKey code279)) = true :=
  Eq.refl true
private theorem edgesRaw279 : ((orderedEdges code279) == edges279) = true :=
  Eq.refl true
private theorem adjRaw279 :
    ((predecessorsFrom code279 vertices279 edges279).toList == adj279.toList) = true :=
  Eq.refl true

private theorem adjChecked279 :
    (letI := codeOrder code279; indexedPredecessors code279.graph) = adj279 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code279 vertices279 increasingRaw279,
    beq_iff_eq.mp edgesRaw279]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw279)

private theorem strict279 :
    4 * codeD code279 < (Fintype.card code279.Vertex - 6) * codeC code279 :=
  MostafaFinal.strict_of_compact code279 adj279 witness279 scaled279 2
    adjChecked279.symm bfsRaw279 scoresRaw279 marginRaw279

private theorem decoded279 : decodeKey 4 [18, 288, 290, 562, 820] = some code279 := by
  have hserial : serialCode code279 = [18, 288, 290, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code279 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 290, 292, 560, 819],
  [17, 291, 291, 560, 819],
  [18, 288, 290, 560, 822],
  [18, 288, 290, 561, 821],
  [18, 288, 290, 562, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code275, code276, code277, code278, code279] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded275, decoded276, decoded277, decoded278, decoded279]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict275
  · exact strict276
  · exact strict277
  · exact strict278
  · exact strict279

end ScoreK4From0275To0280
