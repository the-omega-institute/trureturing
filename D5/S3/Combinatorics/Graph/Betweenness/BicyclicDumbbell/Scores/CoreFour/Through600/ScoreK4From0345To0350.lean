/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0345To0350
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

namespace ScoreK4From0345To0350

private def code345 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 6, 2, 3].get⟩
private def adj345 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 14], [9, 11, 13], [1, 5], [4, 6], [5, 7], [6, 10], [2, 9], [3, 8], [7, 14], [3, 12], [11, 13], [3, 12], [2, 10]]
private def witness345 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 2), (1, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 2), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1), (4, 2)], #v[(4, 1), (3, 1), (4, 2), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (2, 1), (8, 2), (9, 4), (8, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (6, 1), (7, 2), (6, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 1), (8, 2), (7, 1), (3, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 2), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (8, 2), (9, 4), (8, 2), (4, 2), (3, 2), (7, 2), (1, 1), (0, 1), (1, 1), (6, 2)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 1), (8, 2), (7, 1), (3, 1), (2, 1), (6, 1), (2, 2), (1, 1), (0, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1)]]
private def scaled345 : Vector Nat 15 := #v[0, 130, 220, 134, 64, 36, 20, 30, 180, 160, 56, 24, 2, 24, 84]
private def vertices345 : Vector code345.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code345.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code345.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code345.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code345.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code345.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code345.extra 2))⟩]
private def edges345 : List (code345.Vertex × code345.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code345.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code345.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code345.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code345.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code345.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code345.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code345.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code345.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code345.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code345.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code345.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code345.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code345.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code345.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code345.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code345.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw345 : bfsCheck 15 (adjData adj345) (witnessData witness345) = true :=
  Eq.refl true
private theorem scoresRaw345 : scoresCheck 15 4 (witnessData witness345) scaled345.toList = true :=
  Eq.refl true
private theorem marginRaw345 : marginCheck 15 (adjData adj345) scaled345.toList = true :=
  Eq.refl true
private theorem increasingRaw345 : increasing (vertices345.toList.map (vertexKey code345)) = true :=
  Eq.refl true
private theorem edgesRaw345 : ((orderedEdges code345) == edges345) = true :=
  Eq.refl true
private theorem adjRaw345 :
    ((predecessorsFrom code345 vertices345 edges345).toList == adj345.toList) = true :=
  Eq.refl true

private theorem adjChecked345 :
    (letI := codeOrder code345; indexedPredecessors code345.graph) = adj345 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code345 vertices345 increasingRaw345,
    beq_iff_eq.mp edgesRaw345]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw345)

private theorem strict345 :
    4 * codeD code345 < (Fintype.card code345.Vertex - 6) * codeC code345 :=
  MostafaFinal.strict_of_compact code345 adj345 witness345 scaled345 4
    adjChecked345.symm bfsRaw345 scoresRaw345 marginRaw345

private theorem decoded345 : decodeKey 4 [16, 288, 294, 562, 819] = some code345 := by
  have hserial : serialCode code345 = [16, 288, 294, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code345 (by decide) (by decide +kernel)

private def code346 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 7, 0, 4].get⟩
private def adj346 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 14], [2, 9, 12], [1, 5], [4, 6], [5, 7], [6, 8], [7, 13], [3, 10], [9, 11], [10, 12], [3, 11], [8, 14], [2, 13]]
private def witness346 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]
private def scaled346 : Vector Nat 15 := #v[0, 34, 54, 41, 19, 13, 7, 6, 11, 11, 1, 1, 11, 17, 23]
private def vertices346 : Vector code346.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code346.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code346.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code346.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code346.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code346.extra 2))⟩]
private def edges346 : List (code346.Vertex × code346.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code346.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code346.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code346.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code346.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code346.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code346.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code346.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code346.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code346.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code346.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code346.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code346.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code346.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code346.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code346.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw346 : bfsCheck 15 (adjData adj346) (witnessData witness346) = true :=
  Eq.refl true
private theorem scoresRaw346 : scoresCheck 15 1 (witnessData witness346) scaled346.toList = true :=
  Eq.refl true
private theorem marginRaw346 : marginCheck 15 (adjData adj346) scaled346.toList = true :=
  Eq.refl true
private theorem increasingRaw346 : increasing (vertices346.toList.map (vertexKey code346)) = true :=
  Eq.refl true
private theorem edgesRaw346 : ((orderedEdges code346) == edges346) = true :=
  Eq.refl true
private theorem adjRaw346 :
    ((predecessorsFrom code346 vertices346 edges346).toList == adj346.toList) = true :=
  Eq.refl true

private theorem adjChecked346 :
    (letI := codeOrder code346; indexedPredecessors code346.graph) = adj346 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code346 vertices346 increasingRaw346,
    beq_iff_eq.mp edgesRaw346]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw346)

private theorem strict346 :
    4 * codeD code346 < (Fintype.card code346.Vertex - 6) * codeC code346 :=
  MostafaFinal.strict_of_compact code346 adj346 witness346 scaled346 1
    adjChecked346.symm bfsRaw346 scoresRaw346 marginRaw346

private theorem decoded346 : decodeKey 4 [16, 288, 295, 560, 820] = some code346 := by
  have hserial : serialCode code346 = [16, 288, 295, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code346 (by decide) (by decide +kernel)

private def code347 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 7, 1, 3].get⟩
private def adj347 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 14], [8, 10, 12], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 13], [3, 11], [10, 12], [3, 11], [9, 14], [2, 13]]
private def witness347 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (1, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 2), (8, 2), (8, 2), (3, 2), (7, 2), (1, 1), (0, 1), (1, 1), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 1), (7, 1), (2, 1), (6, 1), (2, 2), (1, 1), (0, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1)]]
private def scaled347 : Vector Nat 15 := #v[0, 68, 108, 67, 38, 26, 14, 12, 80, 22, 12, 1, 12, 34, 46]
private def vertices347 : Vector code347.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code347.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code347.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code347.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code347.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code347.extra 2))⟩]
private def edges347 : List (code347.Vertex × code347.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code347.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code347.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code347.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code347.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code347.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code347.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code347.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code347.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code347.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code347.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code347.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code347.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code347.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code347.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code347.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw347 : bfsCheck 15 (adjData adj347) (witnessData witness347) = true :=
  Eq.refl true
private theorem scoresRaw347 : scoresCheck 15 2 (witnessData witness347) scaled347.toList = true :=
  Eq.refl true
private theorem marginRaw347 : marginCheck 15 (adjData adj347) scaled347.toList = true :=
  Eq.refl true
private theorem increasingRaw347 : increasing (vertices347.toList.map (vertexKey code347)) = true :=
  Eq.refl true
private theorem edgesRaw347 : ((orderedEdges code347) == edges347) = true :=
  Eq.refl true
private theorem adjRaw347 :
    ((predecessorsFrom code347 vertices347 edges347).toList == adj347.toList) = true :=
  Eq.refl true

private theorem adjChecked347 :
    (letI := codeOrder code347; indexedPredecessors code347.graph) = adj347 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code347 vertices347 increasingRaw347,
    beq_iff_eq.mp edgesRaw347]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw347)

private theorem strict347 :
    4 * codeD code347 < (Fintype.card code347.Vertex - 6) * codeC code347 :=
  MostafaFinal.strict_of_compact code347 adj347 witness347 scaled347 2
    adjChecked347.symm bfsRaw347 scoresRaw347 marginRaw347

private theorem decoded347 : decodeKey 4 [16, 288, 295, 561, 819] = some code347 := by
  have hserial : serialCode code347 = [16, 288, 295, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code347 (by decide) (by decide +kernel)

private def code348 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 8, 0, 3].get⟩
private def adj348 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 14], [2, 9, 11], [1, 5], [4, 6], [5, 7], [6, 8], [7, 12], [3, 10], [9, 11], [3, 10], [8, 13], [12, 14], [2, 13]]
private def witness348 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 2), (4, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (5, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2), (2, 1), (3, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1), (6, 2), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled348 : Vector Nat 15 := #v[0, 140, 206, 134, 86, 66, 46, 34, 40, 24, 2, 24, 58, 78, 98]
private def vertices348 : Vector code348.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code348.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code348.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code348.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code348.extra 2))⟩]
private def edges348 : List (code348.Vertex × code348.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code348.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code348.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code348.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code348.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code348.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code348.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code348.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code348.extra 2))⟩), (Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code348.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code348.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code348.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code348.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code348.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code348.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw348 : bfsCheck 15 (adjData adj348) (witnessData witness348) = true :=
  Eq.refl true
private theorem scoresRaw348 : scoresCheck 15 4 (witnessData witness348) scaled348.toList = true :=
  Eq.refl true
private theorem marginRaw348 : marginCheck 15 (adjData adj348) scaled348.toList = true :=
  Eq.refl true
private theorem increasingRaw348 : increasing (vertices348.toList.map (vertexKey code348)) = true :=
  Eq.refl true
private theorem edgesRaw348 : ((orderedEdges code348) == edges348) = true :=
  Eq.refl true
private theorem adjRaw348 :
    ((predecessorsFrom code348 vertices348 edges348).toList == adj348.toList) = true :=
  Eq.refl true

private theorem adjChecked348 :
    (letI := codeOrder code348; indexedPredecessors code348.graph) = adj348 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code348 vertices348 increasingRaw348,
    beq_iff_eq.mp edgesRaw348]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw348)

private theorem strict348 :
    4 * codeD code348 < (Fintype.card code348.Vertex - 6) * codeC code348 :=
  MostafaFinal.strict_of_compact code348 adj348 witness348 scaled348 4
    adjChecked348.symm bfsRaw348 scoresRaw348 marginRaw348

private theorem decoded348 : decodeKey 4 [16, 288, 296, 560, 819] = some code348 := by
  have hserial : serialCode code348 = [16, 288, 296, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code348 (by decide) (by decide +kernel)

private def code349 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 0, 9].get⟩
private def adj349 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 5], [1, 2], [2, 6, 14], [1, 2], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness349 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (4, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(9, 4), (8, 4), (6, 2), (7, 2), (5, 2), (7, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (4, 1), (6, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled349 : Vector Nat 15 := #v[0, 54, 162, 44, 212, 44, 102, 82, 62, 42, 32, 42, 62, 82, 102]
private def vertices349 : Vector code349.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code349.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code349.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code349.extra 4))⟩]
private def edges349 : List (code349.Vertex × code349.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code349.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code349.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code349.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code349.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code349.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code349.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code349.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code349.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code349.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code349.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code349.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code349.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code349.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code349.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw349 : bfsCheck 15 (adjData adj349) (witnessData witness349) = true :=
  Eq.refl true
private theorem scoresRaw349 : scoresCheck 15 4 (witnessData witness349) scaled349.toList = true :=
  Eq.refl true
private theorem marginRaw349 : marginCheck 15 (adjData adj349) scaled349.toList = true :=
  Eq.refl true
private theorem increasingRaw349 : increasing (vertices349.toList.map (vertexKey code349)) = true :=
  Eq.refl true
private theorem edgesRaw349 : ((orderedEdges code349) == edges349) = true :=
  Eq.refl true
private theorem adjRaw349 :
    ((predecessorsFrom code349 vertices349 edges349).toList == adj349.toList) = true :=
  Eq.refl true

private theorem adjChecked349 :
    (letI := codeOrder code349; indexedPredecessors code349.graph) = adj349 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code349 vertices349 increasingRaw349,
    beq_iff_eq.mp edgesRaw349]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw349)

private theorem strict349 :
    4 * codeD code349 < (Fintype.card code349.Vertex - 6) * codeC code349 :=
  MostafaFinal.strict_of_compact code349 adj349 witness349 scaled349 4
    adjChecked349.symm bfsRaw349 scoresRaw349 marginRaw349

private theorem decoded349 : decodeKey 4 [16, 289, 289, 560, 825] = some code349 := by
  have hserial : serialCode code349 = [16, 289, 289, 560, 825] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code349 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 294, 562, 819],
  [16, 288, 295, 560, 820],
  [16, 288, 295, 561, 819],
  [16, 288, 296, 560, 819],
  [16, 289, 289, 560, 825]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code345, code346, code347, code348, code349] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded345, decoded346, decoded347, decoded348, decoded349]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict345
  · exact strict346
  · exact strict347
  · exact strict348
  · exact strict349

end ScoreK4From0345To0350
