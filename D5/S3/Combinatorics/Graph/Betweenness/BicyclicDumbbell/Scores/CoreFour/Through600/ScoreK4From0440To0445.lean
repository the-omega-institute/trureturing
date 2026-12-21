/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0440To0445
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

namespace ScoreK4From0440To0445

private def code440 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 6, 0, 3].get⟩
private def adj440 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 14], [2, 3], [3, 11, 13], [2, 7], [6, 8], [7, 9], [8, 10], [9, 14], [5, 12], [11, 13], [5, 12], [3, 10]]
private def witness440 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]
private def scaled440 : Vector Nat 15 := #v[0, 26, 76, 100, 64, 67, 32, 20, 16, 20, 28, 12, 1, 12, 40]
private def vertices440 : Vector code440.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code440.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code440.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code440.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code440.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code440.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code440.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code440.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code440.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code440.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code440.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code440.extra 2))⟩]
private def edges440 : List (code440.Vertex × code440.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code440.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code440.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code440.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code440.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code440.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code440.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code440.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code440.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code440.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code440.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code440.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code440.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code440.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code440.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code440.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code440.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code440.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code440.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code440.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code440.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code440.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code440.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw440 : bfsCheck 15 (adjData adj440) (witnessData witness440) = true :=
  Eq.refl true
private theorem scoresRaw440 : scoresCheck 15 2 (witnessData witness440) scaled440.toList = true :=
  Eq.refl true
private theorem marginRaw440 : marginCheck 15 (adjData adj440) scaled440.toList = true :=
  Eq.refl true
private theorem increasingRaw440 : increasing (vertices440.toList.map (vertexKey code440)) = true :=
  Eq.refl true
private theorem edgesRaw440 : ((orderedEdges code440) == edges440) = true :=
  Eq.refl true
private theorem adjRaw440 :
    ((predecessorsFrom code440 vertices440 edges440).toList == adj440.toList) = true :=
  Eq.refl true

private theorem adjChecked440 :
    (letI := codeOrder code440; indexedPredecessors code440.graph) = adj440 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code440 vertices440 increasingRaw440,
    beq_iff_eq.mp edgesRaw440]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw440)

private theorem strict440 :
    4 * codeD code440 < (Fintype.card code440.Vertex - 6) * codeC code440 :=
  MostafaFinal.strict_of_compact code440 adj440 witness440 scaled440 2
    adjChecked440.symm bfsRaw440 scoresRaw440 marginRaw440

private theorem decoded440 : decodeKey 4 [17, 289, 294, 560, 819] = some code440 := by
  have hserial : serialCode code440 = [17, 289, 294, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code440 (by decide) (by decide +kernel)

private def code441 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 0, 6].get⟩
private def adj441 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 8], [2, 6], [3, 9, 14], [3, 4], [2, 8], [3, 7], [5, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness441 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 2), (8, 2), (7, 2), (4, 1), (6, 1), (3, 1), (5, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (7, 2), (4, 1), (6, 1), (3, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled441 : Vector Nat 15 := #v[0, 26, 52, 102, 31, 102, 41, 31, 41, 38, 22, 6, 6, 22, 38]
private def vertices441 : Vector code441.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code441.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code441.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code441.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code441.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code441.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code441.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code441.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code441.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code441.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code441.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code441.extra 4))⟩]
private def edges441 : List (code441.Vertex × code441.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code441.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code441.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code441.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code441.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code441.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code441.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code441.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code441.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code441.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code441.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code441.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code441.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code441.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code441.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code441.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code441.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code441.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code441.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code441.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code441.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code441.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code441.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw441 : bfsCheck 15 (adjData adj441) (witnessData witness441) = true :=
  Eq.refl true
private theorem scoresRaw441 : scoresCheck 15 2 (witnessData witness441) scaled441.toList = true :=
  Eq.refl true
private theorem marginRaw441 : marginCheck 15 (adjData adj441) scaled441.toList = true :=
  Eq.refl true
private theorem increasingRaw441 : increasing (vertices441.toList.map (vertexKey code441)) = true :=
  Eq.refl true
private theorem edgesRaw441 : ((orderedEdges code441) == edges441) = true :=
  Eq.refl true
private theorem adjRaw441 :
    ((predecessorsFrom code441 vertices441 edges441).toList == adj441.toList) = true :=
  Eq.refl true

private theorem adjChecked441 :
    (letI := codeOrder code441; indexedPredecessors code441.graph) = adj441 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code441 vertices441 increasingRaw441,
    beq_iff_eq.mp edgesRaw441]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw441)

private theorem strict441 :
    4 * codeD code441 < (Fintype.card code441.Vertex - 6) * codeC code441 :=
  MostafaFinal.strict_of_compact code441 adj441 witness441 scaled441 2
    adjChecked441.symm bfsRaw441 scoresRaw441 marginRaw441

private theorem decoded441 : decodeKey 4 [17, 290, 290, 560, 822] = some code441 := by
  have hserial : serialCode code441 = [17, 290, 290, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code441 (by decide) (by decide +kernel)

private def code442 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 1, 5].get⟩
private def adj442 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 8, 9], [2, 6], [9, 10, 14], [3, 4], [2, 8], [3, 7], [3, 5], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]
private def witness442 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 4), (9, 4), (8, 4), (5, 2), (7, 2), (3, 2), (6, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled442 : Vector Nat 15 := #v[0, 52, 104, 204, 62, 188, 82, 62, 82, 192, 62, 26, 8, 26, 62]
private def vertices442 : Vector code442.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code442.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code442.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code442.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code442.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code442.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code442.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code442.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code442.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code442.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code442.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code442.extra 4))⟩]
private def edges442 : List (code442.Vertex × code442.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code442.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code442.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code442.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code442.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code442.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code442.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code442.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code442.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code442.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code442.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code442.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code442.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code442.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code442.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code442.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code442.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code442.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code442.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code442.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code442.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code442.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code442.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw442 : bfsCheck 15 (adjData adj442) (witnessData witness442) = true :=
  Eq.refl true
private theorem scoresRaw442 : scoresCheck 15 4 (witnessData witness442) scaled442.toList = true :=
  Eq.refl true
private theorem marginRaw442 : marginCheck 15 (adjData adj442) scaled442.toList = true :=
  Eq.refl true
private theorem increasingRaw442 : increasing (vertices442.toList.map (vertexKey code442)) = true :=
  Eq.refl true
private theorem edgesRaw442 : ((orderedEdges code442) == edges442) = true :=
  Eq.refl true
private theorem adjRaw442 :
    ((predecessorsFrom code442 vertices442 edges442).toList == adj442.toList) = true :=
  Eq.refl true

private theorem adjChecked442 :
    (letI := codeOrder code442; indexedPredecessors code442.graph) = adj442 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code442 vertices442 increasingRaw442,
    beq_iff_eq.mp edgesRaw442]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw442)

private theorem strict442 :
    4 * codeD code442 < (Fintype.card code442.Vertex - 6) * codeC code442 :=
  MostafaFinal.strict_of_compact code442 adj442 witness442 scaled442 4
    adjChecked442.symm bfsRaw442 scoresRaw442 marginRaw442

private theorem decoded442 : decodeKey 4 [17, 290, 290, 561, 821] = some code442 := by
  have hserial : serialCode code442 = [17, 290, 290, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code442 (by decide) (by decide +kernel)

private def code443 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 2, 4].get⟩
private def adj443 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 8, 9], [2, 6], [10, 11, 14], [3, 4], [2, 8], [3, 7], [3, 10], [5, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness443 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (8, 2), (4, 1), (3, 1), (4, 1), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (7, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (6, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (0, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (5, 1), (7, 1), (2, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (5, 1), (7, 1), (2, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled443 : Vector Nat 15 := #v[0, 26, 52, 102, 31, 82, 41, 31, 41, 96, 90, 22, 2, 2, 22]
private def vertices443 : Vector code443.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code443.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code443.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code443.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code443.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code443.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code443.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code443.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code443.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code443.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code443.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code443.extra 4))⟩]
private def edges443 : List (code443.Vertex × code443.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code443.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code443.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code443.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code443.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code443.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code443.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code443.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code443.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code443.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code443.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code443.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code443.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code443.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code443.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code443.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code443.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code443.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code443.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code443.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code443.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code443.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code443.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw443 : bfsCheck 15 (adjData adj443) (witnessData witness443) = true :=
  Eq.refl true
private theorem scoresRaw443 : scoresCheck 15 2 (witnessData witness443) scaled443.toList = true :=
  Eq.refl true
private theorem marginRaw443 : marginCheck 15 (adjData adj443) scaled443.toList = true :=
  Eq.refl true
private theorem increasingRaw443 : increasing (vertices443.toList.map (vertexKey code443)) = true :=
  Eq.refl true
private theorem edgesRaw443 : ((orderedEdges code443) == edges443) = true :=
  Eq.refl true
private theorem adjRaw443 :
    ((predecessorsFrom code443 vertices443 edges443).toList == adj443.toList) = true :=
  Eq.refl true

private theorem adjChecked443 :
    (letI := codeOrder code443; indexedPredecessors code443.graph) = adj443 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code443 vertices443 increasingRaw443,
    beq_iff_eq.mp edgesRaw443]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw443)

private theorem strict443 :
    4 * codeD code443 < (Fintype.card code443.Vertex - 6) * codeC code443 :=
  MostafaFinal.strict_of_compact code443 adj443 witness443 scaled443 2
    adjChecked443.symm bfsRaw443 scoresRaw443 marginRaw443

private theorem decoded443 : decodeKey 4 [17, 290, 290, 562, 820] = some code443 := by
  have hserial : serialCode code443 = [17, 290, 290, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code443 (by decide) (by decide +kernel)

private def code444 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 3, 3].get⟩
private def adj444 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 8, 9], [2, 6], [11, 12, 14], [3, 4], [2, 8], [3, 7], [3, 10], [9, 11], [5, 10], [5, 13], [12, 14], [5, 13]]
private def witness444 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (9, 2), (4, 1), (3, 1), (4, 1), (6, 2), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (8, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (7, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (4, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (6, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(9, 2), (8, 2), (7, 2), (4, 1), (6, 1), (0, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (5, 1), (7, 1), (1, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (9, 4), (6, 2), (8, 2), (2, 2), (7, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (8, 2), (5, 1), (7, 1), (1, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled444 : Vector Nat 15 := #v[0, 52, 104, 204, 62, 134, 82, 62, 82, 192, 180, 160, 24, 2, 24]
private def vertices444 : Vector code444.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code444.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code444.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code444.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code444.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code444.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code444.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code444.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code444.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code444.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code444.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code444.extra 4))⟩]
private def edges444 : List (code444.Vertex × code444.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code444.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code444.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code444.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code444.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code444.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code444.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code444.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code444.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code444.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code444.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code444.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code444.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code444.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code444.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code444.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code444.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code444.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code444.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code444.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code444.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code444.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code444.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw444 : bfsCheck 15 (adjData adj444) (witnessData witness444) = true :=
  Eq.refl true
private theorem scoresRaw444 : scoresCheck 15 4 (witnessData witness444) scaled444.toList = true :=
  Eq.refl true
private theorem marginRaw444 : marginCheck 15 (adjData adj444) scaled444.toList = true :=
  Eq.refl true
private theorem increasingRaw444 : increasing (vertices444.toList.map (vertexKey code444)) = true :=
  Eq.refl true
private theorem edgesRaw444 : ((orderedEdges code444) == edges444) = true :=
  Eq.refl true
private theorem adjRaw444 :
    ((predecessorsFrom code444 vertices444 edges444).toList == adj444.toList) = true :=
  Eq.refl true

private theorem adjChecked444 :
    (letI := codeOrder code444; indexedPredecessors code444.graph) = adj444 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code444 vertices444 increasingRaw444,
    beq_iff_eq.mp edgesRaw444]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw444)

private theorem strict444 :
    4 * codeD code444 < (Fintype.card code444.Vertex - 6) * codeC code444 :=
  MostafaFinal.strict_of_compact code444 adj444 witness444 scaled444 4
    adjChecked444.symm bfsRaw444 scoresRaw444 marginRaw444

private theorem decoded444 : decodeKey 4 [17, 290, 290, 563, 819] = some code444 := by
  have hserial : serialCode code444 = [17, 290, 290, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code444 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 294, 560, 819],
  [17, 290, 290, 560, 822],
  [17, 290, 290, 561, 821],
  [17, 290, 290, 562, 820],
  [17, 290, 290, 563, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code440, code441, code442, code443, code444] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded440, decoded441, decoded442, decoded443, decoded444]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict440
  · exact strict441
  · exact strict442
  · exact strict443
  · exact strict444

end ScoreK4From0440To0445
