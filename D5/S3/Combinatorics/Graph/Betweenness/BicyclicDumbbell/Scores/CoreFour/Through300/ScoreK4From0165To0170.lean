/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0165To0170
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

namespace ScoreK4From0165To0170

private def code165 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 1, 4].get⟩
private def adj165 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [8, 9, 12], [2, 7], [4, 6], [4, 5], [5, 10], [9, 11], [10, 12], [5, 11]]
private def witness165 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled165 : Vector Nat 13 := #v[0, 22, 61, 40, 76, 66, 4, 7, 70, 18, 2, 2, 18]
private def vertices165 : Vector code165.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code165.extra 4))⟩]
private def edges165 : List (code165.Vertex × code165.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code165.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code165.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw165 : bfsCheck 13 (adjData adj165) (witnessData witness165) = true :=
  Eq.refl true
private theorem scoresRaw165 : scoresCheck 13 2 (witnessData witness165) scaled165.toList = true :=
  Eq.refl true
private theorem marginRaw165 : marginCheck 13 (adjData adj165) scaled165.toList = true :=
  Eq.refl true
private theorem increasingRaw165 : increasing (vertices165.toList.map (vertexKey code165)) = true :=
  Eq.refl true
private theorem edgesRaw165 : ((orderedEdges code165) == edges165) = true :=
  Eq.refl true
private theorem adjRaw165 :
    ((predecessorsFrom code165 vertices165 edges165).toList == adj165.toList) = true :=
  Eq.refl true

private theorem adjChecked165 :
    (letI := codeOrder code165; indexedPredecessors code165.graph) = adj165 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code165 vertices165 increasingRaw165,
    beq_iff_eq.mp edgesRaw165]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw165)

private theorem strict165 :
    4 * codeD code165 < (Fintype.card code165.Vertex - 6) * codeC code165 :=
  MostafaFinal.strict_of_compact code165 adj165 witness165 scaled165 2
    adjChecked165.symm bfsRaw165 scoresRaw165 marginRaw165

private theorem decoded165 : decodeKey 4 [18, 288, 290, 561, 820] = some code165 := by
  have hserial : serialCode code165 = [18, 288, 290, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code165 (by decide) (by decide +kernel)

private def code166 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 2, 3].get⟩
private def adj166 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [9, 10, 12], [2, 7], [4, 6], [4, 9], [5, 8], [5, 11], [10, 12], [5, 11]]
private def witness166 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (2, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled166 : Vector Nat 13 := #v[0, 44, 122, 80, 152, 110, 8, 14, 140, 128, 20, 2, 20]
private def vertices166 : Vector code166.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code166.extra 4))⟩]
private def edges166 : List (code166.Vertex × code166.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code166.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code166.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code166.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code166.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code166.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code166.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code166.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw166 : bfsCheck 13 (adjData adj166) (witnessData witness166) = true :=
  Eq.refl true
private theorem scoresRaw166 : scoresCheck 13 4 (witnessData witness166) scaled166.toList = true :=
  Eq.refl true
private theorem marginRaw166 : marginCheck 13 (adjData adj166) scaled166.toList = true :=
  Eq.refl true
private theorem increasingRaw166 : increasing (vertices166.toList.map (vertexKey code166)) = true :=
  Eq.refl true
private theorem edgesRaw166 : ((orderedEdges code166) == edges166) = true :=
  Eq.refl true
private theorem adjRaw166 :
    ((predecessorsFrom code166 vertices166 edges166).toList == adj166.toList) = true :=
  Eq.refl true

private theorem adjChecked166 :
    (letI := codeOrder code166; indexedPredecessors code166.graph) = adj166 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code166 vertices166 increasingRaw166,
    beq_iff_eq.mp edgesRaw166]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw166)

private theorem strict166 :
    4 * codeD code166 < (Fintype.card code166.Vertex - 6) * codeC code166 :=
  MostafaFinal.strict_of_compact code166 adj166 witness166 scaled166 4
    adjChecked166.symm bfsRaw166 scoresRaw166 marginRaw166

private theorem decoded166 : decodeKey 4 [18, 288, 290, 562, 819] = some code166 := by
  have hserial : serialCode code166 = [18, 288, 290, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code166 (by decide) (by decide +kernel)

private def code167 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 0, 4].get⟩
private def adj167 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 9, 12], [2, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [5, 11]]
private def witness167 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled167 : Vector Nat 13 := #v[0, 11, 33, 20, 39, 33, 4, 1, 6, 9, 1, 1, 9]
private def vertices167 : Vector code167.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code167.extra 4))⟩]
private def edges167 : List (code167.Vertex × code167.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code167.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code167.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code167.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code167.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw167 : bfsCheck 13 (adjData adj167) (witnessData witness167) = true :=
  Eq.refl true
private theorem scoresRaw167 : scoresCheck 13 1 (witnessData witness167) scaled167.toList = true :=
  Eq.refl true
private theorem marginRaw167 : marginCheck 13 (adjData adj167) scaled167.toList = true :=
  Eq.refl true
private theorem increasingRaw167 : increasing (vertices167.toList.map (vertexKey code167)) = true :=
  Eq.refl true
private theorem edgesRaw167 : ((orderedEdges code167) == edges167) = true :=
  Eq.refl true
private theorem adjRaw167 :
    ((predecessorsFrom code167 vertices167 edges167).toList == adj167.toList) = true :=
  Eq.refl true

private theorem adjChecked167 :
    (letI := codeOrder code167; indexedPredecessors code167.graph) = adj167 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code167 vertices167 increasingRaw167,
    beq_iff_eq.mp edgesRaw167]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw167)

private theorem strict167 :
    4 * codeD code167 < (Fintype.card code167.Vertex - 6) * codeC code167 :=
  MostafaFinal.strict_of_compact code167 adj167 witness167 scaled167 1
    adjChecked167.symm bfsRaw167 scoresRaw167 marginRaw167

private theorem decoded167 : decodeKey 4 [18, 288, 291, 560, 820] = some code167 := by
  have hserial : serialCode code167 = [18, 288, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code167 (by decide) (by decide +kernel)

private def code168 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 1, 3].get⟩
private def adj168 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [9, 10, 12], [2, 7], [6, 8], [4, 7], [4, 5], [5, 11], [10, 12], [5, 11]]
private def witness168 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled168 : Vector Nat 13 := #v[0, 22, 66, 40, 78, 55, 8, 2, 12, 64, 10, 1, 10]
private def vertices168 : Vector code168.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code168.extra 4))⟩]
private def edges168 : List (code168.Vertex × code168.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code168.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code168.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code168.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code168.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code168.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code168.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code168.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code168.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw168 : bfsCheck 13 (adjData adj168) (witnessData witness168) = true :=
  Eq.refl true
private theorem scoresRaw168 : scoresCheck 13 2 (witnessData witness168) scaled168.toList = true :=
  Eq.refl true
private theorem marginRaw168 : marginCheck 13 (adjData adj168) scaled168.toList = true :=
  Eq.refl true
private theorem increasingRaw168 : increasing (vertices168.toList.map (vertexKey code168)) = true :=
  Eq.refl true
private theorem edgesRaw168 : ((orderedEdges code168) == edges168) = true :=
  Eq.refl true
private theorem adjRaw168 :
    ((predecessorsFrom code168 vertices168 edges168).toList == adj168.toList) = true :=
  Eq.refl true

private theorem adjChecked168 :
    (letI := codeOrder code168; indexedPredecessors code168.graph) = adj168 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code168 vertices168 increasingRaw168,
    beq_iff_eq.mp edgesRaw168]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw168)

private theorem strict168 :
    4 * codeD code168 < (Fintype.card code168.Vertex - 6) * codeC code168 :=
  MostafaFinal.strict_of_compact code168 adj168 witness168 scaled168 2
    adjChecked168.symm bfsRaw168 scoresRaw168 marginRaw168

private theorem decoded168 : decodeKey 4 [18, 288, 291, 561, 819] = some code168 := by
  have hserial : serialCode code168 = [18, 288, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code168 (by decide) (by decide +kernel)

private def code169 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 4, 0, 3].get⟩
private def adj169 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 10, 12], [2, 7], [6, 8], [7, 9], [4, 8], [5, 11], [10, 12], [5, 11]]
private def witness169 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled169 : Vector Nat 13 := #v[0, 44, 140, 80, 154, 110, 34, 14, 16, 38, 20, 2, 20]
private def vertices169 : Vector code169.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code169.extra 4))⟩]
private def edges169 : List (code169.Vertex × code169.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code169.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code169.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code169.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code169.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw169 : bfsCheck 13 (adjData adj169) (witnessData witness169) = true :=
  Eq.refl true
private theorem scoresRaw169 : scoresCheck 13 4 (witnessData witness169) scaled169.toList = true :=
  Eq.refl true
private theorem marginRaw169 : marginCheck 13 (adjData adj169) scaled169.toList = true :=
  Eq.refl true
private theorem increasingRaw169 : increasing (vertices169.toList.map (vertexKey code169)) = true :=
  Eq.refl true
private theorem edgesRaw169 : ((orderedEdges code169) == edges169) = true :=
  Eq.refl true
private theorem adjRaw169 :
    ((predecessorsFrom code169 vertices169 edges169).toList == adj169.toList) = true :=
  Eq.refl true

private theorem adjChecked169 :
    (letI := codeOrder code169; indexedPredecessors code169.graph) = adj169 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code169 vertices169 increasingRaw169,
    beq_iff_eq.mp edgesRaw169]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw169)

private theorem strict169 :
    4 * codeD code169 < (Fintype.card code169.Vertex - 6) * codeC code169 :=
  MostafaFinal.strict_of_compact code169 adj169 witness169 scaled169 4
    adjChecked169.symm bfsRaw169 scoresRaw169 marginRaw169

private theorem decoded169 : decodeKey 4 [18, 288, 292, 560, 819] = some code169 := by
  have hserial : serialCode code169 = [18, 288, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code169 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 288, 290, 561, 820],
  [18, 288, 290, 562, 819],
  [18, 288, 291, 560, 820],
  [18, 288, 291, 561, 819],
  [18, 288, 292, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code165, code166, code167, code168, code169] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded165, decoded166, decoded167, decoded168, decoded169]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict165
  · exact strict166
  · exact strict167
  · exact strict168
  · exact strict169

end ScoreK4From0165To0170
