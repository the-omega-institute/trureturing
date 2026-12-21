/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0185To0190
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

namespace ScoreK4From0185To0190

private def code185 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 0, 8].get⟩
private def adj185 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 6, 13], [1, 5], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness185 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled185 : Vector Nat 14 := #v[0, 34, 74, 92, 2, 10, 42, 32, 22, 12, 12, 22, 32, 42]
private def vertices185 : Vector code185.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code185.extra 4))⟩]
private def edges185 : List (code185.Vertex × code185.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw185 : bfsCheck 14 (adjData adj185) (witnessData witness185) = true :=
  Eq.refl true
private theorem scoresRaw185 : scoresCheck 14 2 (witnessData witness185) scaled185.toList = true :=
  Eq.refl true
private theorem marginRaw185 : marginCheck 14 (adjData adj185) scaled185.toList = true :=
  Eq.refl true
private theorem increasingRaw185 : increasing (vertices185.toList.map (vertexKey code185)) = true :=
  Eq.refl true
private theorem edgesRaw185 : ((orderedEdges code185) == edges185) = true :=
  Eq.refl true
private theorem adjRaw185 :
    ((predecessorsFrom code185 vertices185 edges185).toList == adj185.toList) = true :=
  Eq.refl true

private theorem adjChecked185 :
    (letI := codeOrder code185; indexedPredecessors code185.graph) = adj185 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code185 vertices185 increasingRaw185,
    beq_iff_eq.mp edgesRaw185]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw185)

private theorem strict185 :
    4 * codeD code185 < (Fintype.card code185.Vertex - 6) * codeC code185 :=
  MostafaFinal.strict_of_compact code185 adj185 witness185 scaled185 2
    adjChecked185.symm bfsRaw185 scoresRaw185 marginRaw185

private theorem decoded185 : decodeKey 4 [16, 288, 290, 560, 824] = some code185 := by
  have hserial : serialCode code185 = [16, 288, 290, 560, 824] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code185 (by decide) (by decide +kernel)

private def code186 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 1, 7].get⟩
private def adj186 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 6], [6, 7, 13], [1, 5], [2, 4], [2, 3], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness186 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (8, 4), (7, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled186 : Vector Nat 14 := #v[0, 68, 148, 186, 4, 20, 160, 78, 54, 30, 18, 30, 54, 78]
private def vertices186 : Vector code186.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code186.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code186.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code186.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code186.extra 4))⟩]
private def edges186 : List (code186.Vertex × code186.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code186.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code186.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code186.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code186.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code186.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code186.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw186 : bfsCheck 14 (adjData adj186) (witnessData witness186) = true :=
  Eq.refl true
private theorem scoresRaw186 : scoresCheck 14 4 (witnessData witness186) scaled186.toList = true :=
  Eq.refl true
private theorem marginRaw186 : marginCheck 14 (adjData adj186) scaled186.toList = true :=
  Eq.refl true
private theorem increasingRaw186 : increasing (vertices186.toList.map (vertexKey code186)) = true :=
  Eq.refl true
private theorem edgesRaw186 : ((orderedEdges code186) == edges186) = true :=
  Eq.refl true
private theorem adjRaw186 :
    ((predecessorsFrom code186 vertices186 edges186).toList == adj186.toList) = true :=
  Eq.refl true

private theorem adjChecked186 :
    (letI := codeOrder code186; indexedPredecessors code186.graph) = adj186 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code186 vertices186 increasingRaw186,
    beq_iff_eq.mp edgesRaw186]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw186)

private theorem strict186 :
    4 * codeD code186 < (Fintype.card code186.Vertex - 6) * codeC code186 :=
  MostafaFinal.strict_of_compact code186 adj186 witness186 scaled186 4
    adjChecked186.symm bfsRaw186 scoresRaw186 marginRaw186

private theorem decoded186 : decodeKey 4 [16, 288, 290, 561, 823] = some code186 := by
  have hserial : serialCode code186 = [16, 288, 290, 561, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code186 (by decide) (by decide +kernel)

private def code187 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 2, 6].get⟩
private def adj187 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 6], [7, 8, 13], [1, 5], [2, 4], [2, 7], [3, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness187 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (8, 2), (7, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled187 : Vector Nat 14 := #v[0, 34, 74, 90, 2, 10, 80, 84, 34, 20, 6, 6, 20, 34]
private def vertices187 : Vector code187.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code187.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code187.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code187.extra 4))⟩]
private def edges187 : List (code187.Vertex × code187.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code187.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code187.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code187.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code187.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code187.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code187.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw187 : bfsCheck 14 (adjData adj187) (witnessData witness187) = true :=
  Eq.refl true
private theorem scoresRaw187 : scoresCheck 14 2 (witnessData witness187) scaled187.toList = true :=
  Eq.refl true
private theorem marginRaw187 : marginCheck 14 (adjData adj187) scaled187.toList = true :=
  Eq.refl true
private theorem increasingRaw187 : increasing (vertices187.toList.map (vertexKey code187)) = true :=
  Eq.refl true
private theorem edgesRaw187 : ((orderedEdges code187) == edges187) = true :=
  Eq.refl true
private theorem adjRaw187 :
    ((predecessorsFrom code187 vertices187 edges187).toList == adj187.toList) = true :=
  Eq.refl true

private theorem adjChecked187 :
    (letI := codeOrder code187; indexedPredecessors code187.graph) = adj187 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code187 vertices187 increasingRaw187,
    beq_iff_eq.mp edgesRaw187]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw187)

private theorem strict187 :
    4 * codeD code187 < (Fintype.card code187.Vertex - 6) * codeC code187 :=
  MostafaFinal.strict_of_compact code187 adj187 witness187 scaled187 2
    adjChecked187.symm bfsRaw187 scoresRaw187 marginRaw187

private theorem decoded187 : decodeKey 4 [16, 288, 290, 562, 822] = some code187 := by
  have hserial : serialCode code187 = [16, 288, 290, 562, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code187 (by decide) (by decide +kernel)

private def code188 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 3, 5].get⟩
private def adj188 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 6], [8, 9, 13], [1, 5], [2, 4], [2, 7], [6, 8], [3, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness188 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(3, 2), (2, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (7, 2), (3, 2), (9, 4), (8, 2), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled188 : Vector Nat 14 := #v[0, 68, 148, 168, 4, 20, 160, 168, 168, 56, 24, 8, 24, 56]
private def vertices188 : Vector code188.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code188.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code188.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code188.extra 4))⟩]
private def edges188 : List (code188.Vertex × code188.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code188.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code188.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code188.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code188.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code188.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code188.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code188.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code188.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code188.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code188.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code188.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code188.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw188 : bfsCheck 14 (adjData adj188) (witnessData witness188) = true :=
  Eq.refl true
private theorem scoresRaw188 : scoresCheck 14 4 (witnessData witness188) scaled188.toList = true :=
  Eq.refl true
private theorem marginRaw188 : marginCheck 14 (adjData adj188) scaled188.toList = true :=
  Eq.refl true
private theorem increasingRaw188 : increasing (vertices188.toList.map (vertexKey code188)) = true :=
  Eq.refl true
private theorem edgesRaw188 : ((orderedEdges code188) == edges188) = true :=
  Eq.refl true
private theorem adjRaw188 :
    ((predecessorsFrom code188 vertices188 edges188).toList == adj188.toList) = true :=
  Eq.refl true

private theorem adjChecked188 :
    (letI := codeOrder code188; indexedPredecessors code188.graph) = adj188 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code188 vertices188 increasingRaw188,
    beq_iff_eq.mp edgesRaw188]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw188)

private theorem strict188 :
    4 * codeD code188 < (Fintype.card code188.Vertex - 6) * codeC code188 :=
  MostafaFinal.strict_of_compact code188 adj188 witness188 scaled188 4
    adjChecked188.symm bfsRaw188 scoresRaw188 marginRaw188

private theorem decoded188 : decodeKey 4 [16, 288, 290, 563, 821] = some code188 := by
  have hserial : serialCode code188 = [16, 288, 290, 563, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code188 (by decide) (by decide +kernel)

private def code189 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 4, 4].get⟩
private def adj189 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 6], [9, 10, 13], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [3, 8], [3, 11], [10, 12], [11, 13], [3, 12]]
private def witness189 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (7, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(3, 2), (2, 2), (1, 1), (6, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (2, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (2, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled189 : Vector Nat 14 := #v[0, 34, 74, 74, 2, 10, 80, 84, 84, 80, 20, 2, 2, 20]
private def vertices189 : Vector code189.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code189.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code189.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code189.extra 4))⟩]
private def edges189 : List (code189.Vertex × code189.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code189.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code189.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code189.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code189.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code189.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code189.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code189.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code189.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw189 : bfsCheck 14 (adjData adj189) (witnessData witness189) = true :=
  Eq.refl true
private theorem scoresRaw189 : scoresCheck 14 2 (witnessData witness189) scaled189.toList = true :=
  Eq.refl true
private theorem marginRaw189 : marginCheck 14 (adjData adj189) scaled189.toList = true :=
  Eq.refl true
private theorem increasingRaw189 : increasing (vertices189.toList.map (vertexKey code189)) = true :=
  Eq.refl true
private theorem edgesRaw189 : ((orderedEdges code189) == edges189) = true :=
  Eq.refl true
private theorem adjRaw189 :
    ((predecessorsFrom code189 vertices189 edges189).toList == adj189.toList) = true :=
  Eq.refl true

private theorem adjChecked189 :
    (letI := codeOrder code189; indexedPredecessors code189.graph) = adj189 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code189 vertices189 increasingRaw189,
    beq_iff_eq.mp edgesRaw189]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw189)

private theorem strict189 :
    4 * codeD code189 < (Fintype.card code189.Vertex - 6) * codeC code189 :=
  MostafaFinal.strict_of_compact code189 adj189 witness189 scaled189 2
    adjChecked189.symm bfsRaw189 scoresRaw189 marginRaw189

private theorem decoded189 : decodeKey 4 [16, 288, 290, 564, 820] = some code189 := by
  have hserial : serialCode code189 = [16, 288, 290, 564, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code189 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 290, 560, 824],
  [16, 288, 290, 561, 823],
  [16, 288, 290, 562, 822],
  [16, 288, 290, 563, 821],
  [16, 288, 290, 564, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code185, code186, code187, code188, code189] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded185, decoded186, decoded187, decoded188, decoded189]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict185
  · exact strict186
  · exact strict187
  · exact strict188
  · exact strict189

end ScoreK4From0185To0190
