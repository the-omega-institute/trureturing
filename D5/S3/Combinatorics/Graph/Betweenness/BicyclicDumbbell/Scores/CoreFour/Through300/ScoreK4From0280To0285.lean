/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0280To0285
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

namespace ScoreK4From0280To0285

private def code280 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 3, 3].get⟩
private def adj280 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [10, 11, 13], [2, 7], [4, 6], [4, 9], [8, 10], [5, 9], [5, 12], [11, 13], [5, 12]]
private def witness280 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (8, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (7, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (6, 2), (2, 2), (8, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled280 : Vector Nat 14 := #v[0, 48, 136, 88, 176, 122, 8, 16, 168, 160, 144, 22, 2, 22]
private def vertices280 : Vector code280.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code280.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code280.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code280.extra 4))⟩]
private def edges280 : List (code280.Vertex × code280.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code280.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code280.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code280.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code280.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code280.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code280.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code280.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code280.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw280 : bfsCheck 14 (adjData adj280) (witnessData witness280) = true :=
  Eq.refl true
private theorem scoresRaw280 : scoresCheck 14 4 (witnessData witness280) scaled280.toList = true :=
  Eq.refl true
private theorem marginRaw280 : marginCheck 14 (adjData adj280) scaled280.toList = true :=
  Eq.refl true
private theorem increasingRaw280 : increasing (vertices280.toList.map (vertexKey code280)) = true :=
  Eq.refl true
private theorem edgesRaw280 : ((orderedEdges code280) == edges280) = true :=
  Eq.refl true
private theorem adjRaw280 :
    ((predecessorsFrom code280 vertices280 edges280).toList == adj280.toList) = true :=
  Eq.refl true

private theorem adjChecked280 :
    (letI := codeOrder code280; indexedPredecessors code280.graph) = adj280 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code280 vertices280 increasingRaw280,
    beq_iff_eq.mp edgesRaw280]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw280)

private theorem strict280 :
    4 * codeD code280 < (Fintype.card code280.Vertex - 6) * codeC code280 :=
  MostafaFinal.strict_of_compact code280 adj280 witness280 scaled280 4
    adjChecked280.symm bfsRaw280 scoresRaw280 marginRaw280

private theorem decoded280 : decodeKey 4 [18, 288, 290, 563, 819] = some code280 := by
  have hserial : serialCode code280 = [18, 288, 290, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code280 (by decide) (by decide +kernel)

private def code281 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 0, 5].get⟩
private def adj281 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 9, 13], [2, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]
private def witness281 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (3, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled281 : Vector Nat 14 := #v[0, 24, 74, 44, 92, 84, 8, 2, 14, 28, 12, 4, 12, 28]
private def vertices281 : Vector code281.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code281.extra 4))⟩]
private def edges281 : List (code281.Vertex × code281.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code281.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code281.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code281.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code281.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code281.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code281.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code281.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw281 : bfsCheck 14 (adjData adj281) (witnessData witness281) = true :=
  Eq.refl true
private theorem scoresRaw281 : scoresCheck 14 2 (witnessData witness281) scaled281.toList = true :=
  Eq.refl true
private theorem marginRaw281 : marginCheck 14 (adjData adj281) scaled281.toList = true :=
  Eq.refl true
private theorem increasingRaw281 : increasing (vertices281.toList.map (vertexKey code281)) = true :=
  Eq.refl true
private theorem edgesRaw281 : ((orderedEdges code281) == edges281) = true :=
  Eq.refl true
private theorem adjRaw281 :
    ((predecessorsFrom code281 vertices281 edges281).toList == adj281.toList) = true :=
  Eq.refl true

private theorem adjChecked281 :
    (letI := codeOrder code281; indexedPredecessors code281.graph) = adj281 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code281 vertices281 increasingRaw281,
    beq_iff_eq.mp edgesRaw281]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw281)

private theorem strict281 :
    4 * codeD code281 < (Fintype.card code281.Vertex - 6) * codeC code281 :=
  MostafaFinal.strict_of_compact code281 adj281 witness281 scaled281 2
    adjChecked281.symm bfsRaw281 scoresRaw281 marginRaw281

private theorem decoded281 : decodeKey 4 [18, 288, 291, 560, 821] = some code281 := by
  have hserial : serialCode code281 = [18, 288, 291, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code281 (by decide) (by decide +kernel)

private def code282 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 1, 4].get⟩
private def adj282 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [9, 10, 13], [2, 7], [6, 8], [4, 7], [4, 5], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness282 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled282 : Vector Nat 14 := #v[0, 12, 37, 22, 46, 37, 4, 1, 7, 40, 10, 1, 1, 10]
private def vertices282 : Vector code282.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code282.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code282.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code282.extra 4))⟩]
private def edges282 : List (code282.Vertex × code282.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code282.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code282.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code282.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code282.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code282.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code282.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code282.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code282.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code282.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code282.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code282.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code282.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw282 : bfsCheck 14 (adjData adj282) (witnessData witness282) = true :=
  Eq.refl true
private theorem scoresRaw282 : scoresCheck 14 1 (witnessData witness282) scaled282.toList = true :=
  Eq.refl true
private theorem marginRaw282 : marginCheck 14 (adjData adj282) scaled282.toList = true :=
  Eq.refl true
private theorem increasingRaw282 : increasing (vertices282.toList.map (vertexKey code282)) = true :=
  Eq.refl true
private theorem edgesRaw282 : ((orderedEdges code282) == edges282) = true :=
  Eq.refl true
private theorem adjRaw282 :
    ((predecessorsFrom code282 vertices282 edges282).toList == adj282.toList) = true :=
  Eq.refl true

private theorem adjChecked282 :
    (letI := codeOrder code282; indexedPredecessors code282.graph) = adj282 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code282 vertices282 increasingRaw282,
    beq_iff_eq.mp edgesRaw282]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw282)

private theorem strict282 :
    4 * codeD code282 < (Fintype.card code282.Vertex - 6) * codeC code282 :=
  MostafaFinal.strict_of_compact code282 adj282 witness282 scaled282 1
    adjChecked282.symm bfsRaw282 scoresRaw282 marginRaw282

private theorem decoded282 : decodeKey 4 [18, 288, 291, 561, 820] = some code282 := by
  have hserial : serialCode code282 = [18, 288, 291, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code282 (by decide) (by decide +kernel)

private def code283 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 2, 3].get⟩
private def adj283 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [10, 11, 13], [2, 7], [6, 8], [4, 7], [4, 10], [5, 9], [5, 12], [11, 13], [5, 12]]
private def witness283 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled283 : Vector Nat 14 := #v[0, 24, 74, 44, 92, 61, 8, 2, 14, 80, 72, 11, 1, 11]
private def vertices283 : Vector code283.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code283.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code283.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code283.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code283.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code283.extra 4))⟩]
private def edges283 : List (code283.Vertex × code283.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code283.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code283.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code283.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code283.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code283.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code283.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code283.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code283.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code283.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code283.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code283.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code283.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code283.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code283.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code283.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw283 : bfsCheck 14 (adjData adj283) (witnessData witness283) = true :=
  Eq.refl true
private theorem scoresRaw283 : scoresCheck 14 2 (witnessData witness283) scaled283.toList = true :=
  Eq.refl true
private theorem marginRaw283 : marginCheck 14 (adjData adj283) scaled283.toList = true :=
  Eq.refl true
private theorem increasingRaw283 : increasing (vertices283.toList.map (vertexKey code283)) = true :=
  Eq.refl true
private theorem edgesRaw283 : ((orderedEdges code283) == edges283) = true :=
  Eq.refl true
private theorem adjRaw283 :
    ((predecessorsFrom code283 vertices283 edges283).toList == adj283.toList) = true :=
  Eq.refl true

private theorem adjChecked283 :
    (letI := codeOrder code283; indexedPredecessors code283.graph) = adj283 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code283 vertices283 increasingRaw283,
    beq_iff_eq.mp edgesRaw283]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw283)

private theorem strict283 :
    4 * codeD code283 < (Fintype.card code283.Vertex - 6) * codeC code283 :=
  MostafaFinal.strict_of_compact code283 adj283 witness283 scaled283 2
    adjChecked283.symm bfsRaw283 scoresRaw283 marginRaw283

private theorem decoded283 : decodeKey 4 [18, 288, 291, 562, 819] = some code283 := by
  have hserial : serialCode code283 = [18, 288, 291, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code283 (by decide) (by decide +kernel)

private def code284 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 4, 0, 4].get⟩
private def adj284 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 10, 13], [2, 7], [6, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness284 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled284 : Vector Nat 14 := #v[0, 24, 79, 44, 93, 74, 18, 7, 9, 22, 20, 2, 2, 20]
private def vertices284 : Vector code284.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code284.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code284.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code284.extra 4))⟩]
private def edges284 : List (code284.Vertex × code284.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code284.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code284.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code284.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code284.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code284.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code284.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code284.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code284.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw284 : bfsCheck 14 (adjData adj284) (witnessData witness284) = true :=
  Eq.refl true
private theorem scoresRaw284 : scoresCheck 14 2 (witnessData witness284) scaled284.toList = true :=
  Eq.refl true
private theorem marginRaw284 : marginCheck 14 (adjData adj284) scaled284.toList = true :=
  Eq.refl true
private theorem increasingRaw284 : increasing (vertices284.toList.map (vertexKey code284)) = true :=
  Eq.refl true
private theorem edgesRaw284 : ((orderedEdges code284) == edges284) = true :=
  Eq.refl true
private theorem adjRaw284 :
    ((predecessorsFrom code284 vertices284 edges284).toList == adj284.toList) = true :=
  Eq.refl true

private theorem adjChecked284 :
    (letI := codeOrder code284; indexedPredecessors code284.graph) = adj284 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code284 vertices284 increasingRaw284,
    beq_iff_eq.mp edgesRaw284]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw284)

private theorem strict284 :
    4 * codeD code284 < (Fintype.card code284.Vertex - 6) * codeC code284 :=
  MostafaFinal.strict_of_compact code284 adj284 witness284 scaled284 2
    adjChecked284.symm bfsRaw284 scoresRaw284 marginRaw284

private theorem decoded284 : decodeKey 4 [18, 288, 292, 560, 820] = some code284 := by
  have hserial : serialCode code284 = [18, 288, 292, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code284 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 288, 290, 563, 819],
  [18, 288, 291, 560, 821],
  [18, 288, 291, 561, 820],
  [18, 288, 291, 562, 819],
  [18, 288, 292, 560, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code280, code281, code282, code283, code284] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded280, decoded281, decoded282, decoded283, decoded284]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict280
  · exact strict281
  · exact strict282
  · exact strict283
  · exact strict284

end ScoreK4From0280To0285
