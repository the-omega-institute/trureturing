/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0190To0195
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

namespace ScoreK4From0190To0195

private def code190 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 5, 3].get⟩
private def adj190 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 6], [10, 11, 13], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9], [3, 12], [11, 13], [3, 12]]
private def witness190 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (8, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (7, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (6, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 1), (7, 1), (6, 1), (0, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (8, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(3, 2), (2, 2), (1, 1), (7, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (1, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (8, 2), (2, 2), (10, 4), (9, 2), (7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (1, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled190 : Vector Nat 14 := #v[0, 68, 148, 122, 4, 20, 160, 168, 168, 160, 144, 22, 2, 22]
private def vertices190 : Vector code190.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code190.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code190.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code190.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code190.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code190.extra 4))⟩]
private def edges190 : List (code190.Vertex × code190.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code190.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code190.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code190.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code190.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code190.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code190.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code190.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code190.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code190.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code190.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw190 : bfsCheck 14 (adjData adj190) (witnessData witness190) = true :=
  Eq.refl true
private theorem scoresRaw190 : scoresCheck 14 4 (witnessData witness190) scaled190.toList = true :=
  Eq.refl true
private theorem marginRaw190 : marginCheck 14 (adjData adj190) scaled190.toList = true :=
  Eq.refl true
private theorem increasingRaw190 : increasing (vertices190.toList.map (vertexKey code190)) = true :=
  Eq.refl true
private theorem edgesRaw190 : ((orderedEdges code190) == edges190) = true :=
  Eq.refl true
private theorem adjRaw190 :
    ((predecessorsFrom code190 vertices190 edges190).toList == adj190.toList) = true :=
  Eq.refl true

private theorem adjChecked190 :
    (letI := codeOrder code190; indexedPredecessors code190.graph) = adj190 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code190 vertices190 increasingRaw190,
    beq_iff_eq.mp edgesRaw190]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw190)

private theorem strict190 :
    4 * codeD code190 < (Fintype.card code190.Vertex - 6) * codeC code190 :=
  MostafaFinal.strict_of_compact code190 adj190 witness190 scaled190 4
    adjChecked190.symm bfsRaw190 scoresRaw190 marginRaw190

private theorem decoded190 : decodeKey 4 [16, 288, 290, 565, 819] = some code190 := by
  have hserial : serialCode code190 = [16, 288, 290, 565, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code190 (by decide) (by decide +kernel)

private def code191 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 0, 7].get⟩
private def adj191 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 7, 13], [1, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness191 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (7, 2), (7, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled191 : Vector Nat 14 := #v[0, 42, 84, 93, 4, 2, 18, 39, 27, 15, 9, 15, 27, 39]
private def vertices191 : Vector code191.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code191.extra 4))⟩]
private def edges191 : List (code191.Vertex × code191.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code191.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code191.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code191.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw191 : bfsCheck 14 (adjData adj191) (witnessData witness191) = true :=
  Eq.refl true
private theorem scoresRaw191 : scoresCheck 14 2 (witnessData witness191) scaled191.toList = true :=
  Eq.refl true
private theorem marginRaw191 : marginCheck 14 (adjData adj191) scaled191.toList = true :=
  Eq.refl true
private theorem increasingRaw191 : increasing (vertices191.toList.map (vertexKey code191)) = true :=
  Eq.refl true
private theorem edgesRaw191 : ((orderedEdges code191) == edges191) = true :=
  Eq.refl true
private theorem adjRaw191 :
    ((predecessorsFrom code191 vertices191 edges191).toList == adj191.toList) = true :=
  Eq.refl true

private theorem adjChecked191 :
    (letI := codeOrder code191; indexedPredecessors code191.graph) = adj191 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code191 vertices191 increasingRaw191,
    beq_iff_eq.mp edgesRaw191]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw191)

private theorem strict191 :
    4 * codeD code191 < (Fintype.card code191.Vertex - 6) * codeC code191 :=
  MostafaFinal.strict_of_compact code191 adj191 witness191 scaled191 2
    adjChecked191.symm bfsRaw191 scoresRaw191 marginRaw191

private theorem decoded191 : decodeKey 4 [16, 288, 291, 560, 823] = some code191 := by
  have hserial : serialCode code191 = [16, 288, 291, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code191 (by decide) (by decide +kernel)

private def code192 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 1, 6].get⟩
private def adj192 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 7], [7, 8, 13], [1, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness192 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 1), (7, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled192 : Vector Nat 14 := #v[0, 21, 42, 45, 2, 1, 9, 42, 17, 10, 3, 3, 10, 17]
private def vertices192 : Vector code192.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code192.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code192.extra 4))⟩]
private def edges192 : List (code192.Vertex × code192.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code192.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code192.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code192.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code192.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code192.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw192 : bfsCheck 14 (adjData adj192) (witnessData witness192) = true :=
  Eq.refl true
private theorem scoresRaw192 : scoresCheck 14 1 (witnessData witness192) scaled192.toList = true :=
  Eq.refl true
private theorem marginRaw192 : marginCheck 14 (adjData adj192) scaled192.toList = true :=
  Eq.refl true
private theorem increasingRaw192 : increasing (vertices192.toList.map (vertexKey code192)) = true :=
  Eq.refl true
private theorem edgesRaw192 : ((orderedEdges code192) == edges192) = true :=
  Eq.refl true
private theorem adjRaw192 :
    ((predecessorsFrom code192 vertices192 edges192).toList == adj192.toList) = true :=
  Eq.refl true

private theorem adjChecked192 :
    (letI := codeOrder code192; indexedPredecessors code192.graph) = adj192 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code192 vertices192 increasingRaw192,
    beq_iff_eq.mp edgesRaw192]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw192)

private theorem strict192 :
    4 * codeD code192 < (Fintype.card code192.Vertex - 6) * codeC code192 :=
  MostafaFinal.strict_of_compact code192 adj192 witness192 scaled192 1
    adjChecked192.symm bfsRaw192 scoresRaw192 marginRaw192

private theorem decoded192 : decodeKey 4 [16, 288, 291, 561, 822] = some code192 := by
  have hserial : serialCode code192 = [16, 288, 291, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code192 (by decide) (by decide +kernel)

private def code193 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 2, 5].get⟩
private def adj193 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 7], [8, 9, 13], [1, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness193 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (8, 2), (8, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled193 : Vector Nat 14 := #v[0, 42, 84, 84, 4, 2, 18, 84, 84, 28, 12, 4, 12, 28]
private def vertices193 : Vector code193.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code193.extra 4))⟩]
private def edges193 : List (code193.Vertex × code193.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code193.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code193.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code193.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code193.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code193.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code193.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code193.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code193.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code193.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code193.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw193 : bfsCheck 14 (adjData adj193) (witnessData witness193) = true :=
  Eq.refl true
private theorem scoresRaw193 : scoresCheck 14 2 (witnessData witness193) scaled193.toList = true :=
  Eq.refl true
private theorem marginRaw193 : marginCheck 14 (adjData adj193) scaled193.toList = true :=
  Eq.refl true
private theorem increasingRaw193 : increasing (vertices193.toList.map (vertexKey code193)) = true :=
  Eq.refl true
private theorem edgesRaw193 : ((orderedEdges code193) == edges193) = true :=
  Eq.refl true
private theorem adjRaw193 :
    ((predecessorsFrom code193 vertices193 edges193).toList == adj193.toList) = true :=
  Eq.refl true

private theorem adjChecked193 :
    (letI := codeOrder code193; indexedPredecessors code193.graph) = adj193 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code193 vertices193 increasingRaw193,
    beq_iff_eq.mp edgesRaw193]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw193)

private theorem strict193 :
    4 * codeD code193 < (Fintype.card code193.Vertex - 6) * codeC code193 :=
  MostafaFinal.strict_of_compact code193 adj193 witness193 scaled193 2
    adjChecked193.symm bfsRaw193 scoresRaw193 marginRaw193

private theorem decoded193 : decodeKey 4 [16, 288, 291, 562, 821] = some code193 := by
  have hserial : serialCode code193 = [16, 288, 291, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code193 (by decide) (by decide +kernel)

private def code194 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 3, 4].get⟩
private def adj194 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 7], [9, 10, 13], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [3, 8], [3, 11], [10, 12], [11, 13], [3, 12]]
private def witness194 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled194 : Vector Nat 14 := #v[0, 21, 42, 37, 2, 1, 9, 42, 42, 40, 10, 1, 1, 10]
private def vertices194 : Vector code194.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code194.extra 4))⟩]
private def edges194 : List (code194.Vertex × code194.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code194.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code194.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code194.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code194.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code194.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code194.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code194.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw194 : bfsCheck 14 (adjData adj194) (witnessData witness194) = true :=
  Eq.refl true
private theorem scoresRaw194 : scoresCheck 14 1 (witnessData witness194) scaled194.toList = true :=
  Eq.refl true
private theorem marginRaw194 : marginCheck 14 (adjData adj194) scaled194.toList = true :=
  Eq.refl true
private theorem increasingRaw194 : increasing (vertices194.toList.map (vertexKey code194)) = true :=
  Eq.refl true
private theorem edgesRaw194 : ((orderedEdges code194) == edges194) = true :=
  Eq.refl true
private theorem adjRaw194 :
    ((predecessorsFrom code194 vertices194 edges194).toList == adj194.toList) = true :=
  Eq.refl true

private theorem adjChecked194 :
    (letI := codeOrder code194; indexedPredecessors code194.graph) = adj194 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code194 vertices194 increasingRaw194,
    beq_iff_eq.mp edgesRaw194]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw194)

private theorem strict194 :
    4 * codeD code194 < (Fintype.card code194.Vertex - 6) * codeC code194 :=
  MostafaFinal.strict_of_compact code194 adj194 witness194 scaled194 1
    adjChecked194.symm bfsRaw194 scoresRaw194 marginRaw194

private theorem decoded194 : decodeKey 4 [16, 288, 291, 563, 820] = some code194 := by
  have hserial : serialCode code194 = [16, 288, 291, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code194 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 290, 565, 819],
  [16, 288, 291, 560, 823],
  [16, 288, 291, 561, 822],
  [16, 288, 291, 562, 821],
  [16, 288, 291, 563, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code190, code191, code192, code193, code194] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded190, decoded191, decoded192, decoded193, decoded194]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict190
  · exact strict191
  · exact strict192
  · exact strict193
  · exact strict194

end ScoreK4From0190To0195
