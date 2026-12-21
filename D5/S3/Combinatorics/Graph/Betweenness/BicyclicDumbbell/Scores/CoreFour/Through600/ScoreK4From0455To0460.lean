/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0455To0460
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

namespace ScoreK4From0455To0460

private def code455 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 1, 6].get⟩
private def adj455 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [8, 9, 14], [2, 7], [4, 6], [4, 5], [5, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness455 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled455 : Vector Nat 15 := #v[0, 26, 75, 48, 100, 102, 4, 9, 98, 38, 22, 6, 6, 22, 38]
private def vertices455 : Vector code455.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code455.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code455.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code455.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code455.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code455.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code455.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code455.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code455.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code455.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code455.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code455.extra 4))⟩]
private def edges455 : List (code455.Vertex × code455.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code455.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code455.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code455.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code455.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code455.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code455.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code455.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code455.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code455.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code455.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code455.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code455.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code455.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code455.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code455.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code455.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code455.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code455.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code455.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code455.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code455.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code455.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw455 : bfsCheck 15 (adjData adj455) (witnessData witness455) = true :=
  Eq.refl true
private theorem scoresRaw455 : scoresCheck 15 2 (witnessData witness455) scaled455.toList = true :=
  Eq.refl true
private theorem marginRaw455 : marginCheck 15 (adjData adj455) scaled455.toList = true :=
  Eq.refl true
private theorem increasingRaw455 : increasing (vertices455.toList.map (vertexKey code455)) = true :=
  Eq.refl true
private theorem edgesRaw455 : ((orderedEdges code455) == edges455) = true :=
  Eq.refl true
private theorem adjRaw455 :
    ((predecessorsFrom code455 vertices455 edges455).toList == adj455.toList) = true :=
  Eq.refl true

private theorem adjChecked455 :
    (letI := codeOrder code455; indexedPredecessors code455.graph) = adj455 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code455 vertices455 increasingRaw455,
    beq_iff_eq.mp edgesRaw455]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw455)

private theorem strict455 :
    4 * codeD code455 < (Fintype.card code455.Vertex - 6) * codeC code455 :=
  MostafaFinal.strict_of_compact code455 adj455 witness455 scaled455 2
    adjChecked455.symm bfsRaw455 scoresRaw455 marginRaw455

private theorem decoded455 : decodeKey 4 [18, 288, 290, 561, 822] = some code455 := by
  have hserial : serialCode code455 = [18, 288, 290, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code455 (by decide) (by decide +kernel)

private def code456 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 2, 5].get⟩
private def adj456 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [9, 10, 14], [2, 7], [4, 6], [4, 9], [5, 8], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness456 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (6, 2), (3, 2), (8, 4), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled456 : Vector Nat 15 := #v[0, 52, 150, 96, 200, 188, 8, 18, 196, 192, 62, 26, 8, 26, 62]
private def vertices456 : Vector code456.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code456.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code456.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code456.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code456.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code456.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code456.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code456.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code456.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code456.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code456.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code456.extra 4))⟩]
private def edges456 : List (code456.Vertex × code456.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code456.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code456.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code456.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code456.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code456.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code456.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code456.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code456.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code456.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code456.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code456.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code456.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code456.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code456.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code456.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code456.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code456.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code456.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code456.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code456.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code456.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code456.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw456 : bfsCheck 15 (adjData adj456) (witnessData witness456) = true :=
  Eq.refl true
private theorem scoresRaw456 : scoresCheck 15 4 (witnessData witness456) scaled456.toList = true :=
  Eq.refl true
private theorem marginRaw456 : marginCheck 15 (adjData adj456) scaled456.toList = true :=
  Eq.refl true
private theorem increasingRaw456 : increasing (vertices456.toList.map (vertexKey code456)) = true :=
  Eq.refl true
private theorem edgesRaw456 : ((orderedEdges code456) == edges456) = true :=
  Eq.refl true
private theorem adjRaw456 :
    ((predecessorsFrom code456 vertices456 edges456).toList == adj456.toList) = true :=
  Eq.refl true

private theorem adjChecked456 :
    (letI := codeOrder code456; indexedPredecessors code456.graph) = adj456 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code456 vertices456 increasingRaw456,
    beq_iff_eq.mp edgesRaw456]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw456)

private theorem strict456 :
    4 * codeD code456 < (Fintype.card code456.Vertex - 6) * codeC code456 :=
  MostafaFinal.strict_of_compact code456 adj456 witness456 scaled456 4
    adjChecked456.symm bfsRaw456 scoresRaw456 marginRaw456

private theorem decoded456 : decodeKey 4 [18, 288, 290, 562, 821] = some code456 := by
  have hserial : serialCode code456 = [18, 288, 290, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code456 (by decide) (by decide +kernel)

private def code457 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 3, 4].get⟩
private def adj457 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [10, 11, 14], [2, 7], [4, 6], [4, 9], [8, 10], [5, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness457 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (8, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (7, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled457 : Vector Nat 15 := #v[0, 26, 75, 48, 100, 82, 4, 9, 98, 96, 90, 22, 2, 2, 22]
private def vertices457 : Vector code457.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code457.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code457.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code457.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code457.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code457.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code457.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code457.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code457.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code457.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code457.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code457.extra 4))⟩]
private def edges457 : List (code457.Vertex × code457.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code457.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code457.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code457.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code457.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code457.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code457.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code457.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code457.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code457.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code457.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code457.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code457.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code457.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code457.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code457.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code457.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code457.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code457.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code457.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code457.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code457.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code457.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw457 : bfsCheck 15 (adjData adj457) (witnessData witness457) = true :=
  Eq.refl true
private theorem scoresRaw457 : scoresCheck 15 2 (witnessData witness457) scaled457.toList = true :=
  Eq.refl true
private theorem marginRaw457 : marginCheck 15 (adjData adj457) scaled457.toList = true :=
  Eq.refl true
private theorem increasingRaw457 : increasing (vertices457.toList.map (vertexKey code457)) = true :=
  Eq.refl true
private theorem edgesRaw457 : ((orderedEdges code457) == edges457) = true :=
  Eq.refl true
private theorem adjRaw457 :
    ((predecessorsFrom code457 vertices457 edges457).toList == adj457.toList) = true :=
  Eq.refl true

private theorem adjChecked457 :
    (letI := codeOrder code457; indexedPredecessors code457.graph) = adj457 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code457 vertices457 increasingRaw457,
    beq_iff_eq.mp edgesRaw457]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw457)

private theorem strict457 :
    4 * codeD code457 < (Fintype.card code457.Vertex - 6) * codeC code457 :=
  MostafaFinal.strict_of_compact code457 adj457 witness457 scaled457 2
    adjChecked457.symm bfsRaw457 scoresRaw457 marginRaw457

private theorem decoded457 : decodeKey 4 [18, 288, 290, 563, 820] = some code457 := by
  have hserial : serialCode code457 = [18, 288, 290, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code457 (by decide) (by decide +kernel)

private def code458 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 4, 3].get⟩
private def adj458 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [11, 12, 14], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness458 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (9, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 1), (8, 1), (10, 1), (11, 2), (10, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (8, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (6, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (7, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (5, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (0, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (7, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (6, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 2), (10, 2), (8, 2), (9, 2), (7, 2), (2, 2), (9, 4), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (7, 1), (8, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled458 : Vector Nat 15 := #v[0, 52, 150, 96, 200, 134, 8, 18, 196, 192, 180, 160, 24, 2, 24]
private def vertices458 : Vector code458.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code458.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code458.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code458.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code458.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code458.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code458.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code458.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code458.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code458.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code458.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code458.extra 4))⟩]
private def edges458 : List (code458.Vertex × code458.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code458.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code458.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code458.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code458.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code458.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code458.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code458.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code458.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code458.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code458.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code458.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code458.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code458.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code458.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code458.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code458.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code458.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code458.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code458.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code458.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code458.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code458.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw458 : bfsCheck 15 (adjData adj458) (witnessData witness458) = true :=
  Eq.refl true
private theorem scoresRaw458 : scoresCheck 15 4 (witnessData witness458) scaled458.toList = true :=
  Eq.refl true
private theorem marginRaw458 : marginCheck 15 (adjData adj458) scaled458.toList = true :=
  Eq.refl true
private theorem increasingRaw458 : increasing (vertices458.toList.map (vertexKey code458)) = true :=
  Eq.refl true
private theorem edgesRaw458 : ((orderedEdges code458) == edges458) = true :=
  Eq.refl true
private theorem adjRaw458 :
    ((predecessorsFrom code458 vertices458 edges458).toList == adj458.toList) = true :=
  Eq.refl true

private theorem adjChecked458 :
    (letI := codeOrder code458; indexedPredecessors code458.graph) = adj458 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code458 vertices458 increasingRaw458,
    beq_iff_eq.mp edgesRaw458]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw458)

private theorem strict458 :
    4 * codeD code458 < (Fintype.card code458.Vertex - 6) * codeC code458 :=
  MostafaFinal.strict_of_compact code458 adj458 witness458 scaled458 4
    adjChecked458.symm bfsRaw458 scoresRaw458 marginRaw458

private theorem decoded458 : decodeKey 4 [18, 288, 290, 564, 819] = some code458 := by
  have hserial : serialCode code458 = [18, 288, 290, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code458 (by decide) (by decide +kernel)

private def code459 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 0, 6].get⟩
private def adj459 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 9, 14], [2, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness459 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled459 : Vector Nat 15 := #v[0, 13, 41, 24, 53, 51, 4, 1, 8, 19, 11, 3, 3, 11, 19]
private def vertices459 : Vector code459.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code459.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code459.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code459.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code459.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code459.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code459.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code459.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code459.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code459.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code459.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code459.extra 4))⟩]
private def edges459 : List (code459.Vertex × code459.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code459.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code459.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code459.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code459.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code459.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code459.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code459.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code459.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code459.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code459.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code459.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code459.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code459.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code459.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code459.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code459.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code459.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code459.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code459.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code459.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code459.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code459.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw459 : bfsCheck 15 (adjData adj459) (witnessData witness459) = true :=
  Eq.refl true
private theorem scoresRaw459 : scoresCheck 15 1 (witnessData witness459) scaled459.toList = true :=
  Eq.refl true
private theorem marginRaw459 : marginCheck 15 (adjData adj459) scaled459.toList = true :=
  Eq.refl true
private theorem increasingRaw459 : increasing (vertices459.toList.map (vertexKey code459)) = true :=
  Eq.refl true
private theorem edgesRaw459 : ((orderedEdges code459) == edges459) = true :=
  Eq.refl true
private theorem adjRaw459 :
    ((predecessorsFrom code459 vertices459 edges459).toList == adj459.toList) = true :=
  Eq.refl true

private theorem adjChecked459 :
    (letI := codeOrder code459; indexedPredecessors code459.graph) = adj459 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code459 vertices459 increasingRaw459,
    beq_iff_eq.mp edgesRaw459]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw459)

private theorem strict459 :
    4 * codeD code459 < (Fintype.card code459.Vertex - 6) * codeC code459 :=
  MostafaFinal.strict_of_compact code459 adj459 witness459 scaled459 1
    adjChecked459.symm bfsRaw459 scoresRaw459 marginRaw459

private theorem decoded459 : decodeKey 4 [18, 288, 291, 560, 822] = some code459 := by
  have hserial : serialCode code459 = [18, 288, 291, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code459 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 288, 290, 561, 822],
  [18, 288, 290, 562, 821],
  [18, 288, 290, 563, 820],
  [18, 288, 290, 564, 819],
  [18, 288, 291, 560, 822]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code455, code456, code457, code458, code459] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded455, decoded456, decoded457, decoded458, decoded459]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict455
  · exact strict456
  · exact strict457
  · exact strict458
  · exact strict459

end ScoreK4From0455To0460
