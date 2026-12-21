/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0150To0155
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

namespace ScoreK4From0150To0155

private def code150 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 5, 0, 3].get⟩
private def adj150 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 10, 12], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [4, 11]]
private def witness150 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled150 : Vector Nat 13 := #v[0, 22, 62, 78, 55, 22, 10, 6, 14, 26, 10, 1, 10]
private def vertices150 : Vector code150.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code150.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code150.extra 4))⟩]
private def edges150 : List (code150.Vertex × code150.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code150.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code150.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code150.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code150.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code150.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw150 : bfsCheck 13 (adjData adj150) (witnessData witness150) = true :=
  Eq.refl true
private theorem scoresRaw150 : scoresCheck 13 2 (witnessData witness150) scaled150.toList = true :=
  Eq.refl true
private theorem marginRaw150 : marginCheck 13 (adjData adj150) scaled150.toList = true :=
  Eq.refl true
private theorem increasingRaw150 : increasing (vertices150.toList.map (vertexKey code150)) = true :=
  Eq.refl true
private theorem edgesRaw150 : ((orderedEdges code150) == edges150) = true :=
  Eq.refl true
private theorem adjRaw150 :
    ((predecessorsFrom code150 vertices150 edges150).toList == adj150.toList) = true :=
  Eq.refl true

private theorem adjChecked150 :
    (letI := codeOrder code150; indexedPredecessors code150.graph) = adj150 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code150 vertices150 increasingRaw150,
    beq_iff_eq.mp edgesRaw150]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw150)

private theorem strict150 :
    4 * codeD code150 < (Fintype.card code150.Vertex - 6) * codeC code150 :=
  MostafaFinal.strict_of_compact code150 adj150 witness150 scaled150 2
    adjChecked150.symm bfsRaw150 scoresRaw150 marginRaw150

private theorem decoded150 : decodeKey 4 [17, 288, 293, 560, 819] = some code150 := by
  have hserial : serialCode code150 = [17, 288, 293, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code150 (by decide) (by decide +kernel)

private def code151 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 0, 6].get⟩
private def adj151 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 6], [2, 3], [3, 7, 12], [2, 3], [5, 8], [7, 9], [8, 10], [9, 11], [10, 12], [5, 11]]
private def witness151 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled151 : Vector Nat 13 := #v[0, 22, 41, 71, 24, 78, 24, 30, 18, 6, 6, 18, 30]
private def vertices151 : Vector code151.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code151.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code151.extra 4))⟩]
private def edges151 : List (code151.Vertex × code151.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code151.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code151.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw151 : bfsCheck 13 (adjData adj151) (witnessData witness151) = true :=
  Eq.refl true
private theorem scoresRaw151 : scoresCheck 13 2 (witnessData witness151) scaled151.toList = true :=
  Eq.refl true
private theorem marginRaw151 : marginCheck 13 (adjData adj151) scaled151.toList = true :=
  Eq.refl true
private theorem increasingRaw151 : increasing (vertices151.toList.map (vertexKey code151)) = true :=
  Eq.refl true
private theorem edgesRaw151 : ((orderedEdges code151) == edges151) = true :=
  Eq.refl true
private theorem adjRaw151 :
    ((predecessorsFrom code151 vertices151 edges151).toList == adj151.toList) = true :=
  Eq.refl true

private theorem adjChecked151 :
    (letI := codeOrder code151; indexedPredecessors code151.graph) = adj151 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code151 vertices151 increasingRaw151,
    beq_iff_eq.mp edgesRaw151]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw151)

private theorem strict151 :
    4 * codeD code151 < (Fintype.card code151.Vertex - 6) * codeC code151 :=
  MostafaFinal.strict_of_compact code151 adj151 witness151 scaled151 2
    adjChecked151.symm bfsRaw151 scoresRaw151 marginRaw151

private theorem decoded151 : decodeKey 4 [17, 289, 289, 560, 822] = some code151 := by
  have hserial : serialCode code151 = [17, 289, 289, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code151 (by decide) (by decide +kernel)

private def code152 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 1, 5].get⟩
private def adj152 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [7, 8, 12], [2, 3], [3, 5], [5, 9], [8, 10], [9, 11], [10, 12], [5, 11]]
private def witness152 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (7, 4), (5, 2), (6, 2), (3, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled152 : Vector Nat 13 := #v[0, 44, 82, 142, 48, 148, 48, 144, 50, 22, 8, 22, 50]
private def vertices152 : Vector code152.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code152.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code152.extra 4))⟩]
private def edges152 : List (code152.Vertex × code152.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code152.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code152.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw152 : bfsCheck 13 (adjData adj152) (witnessData witness152) = true :=
  Eq.refl true
private theorem scoresRaw152 : scoresCheck 13 4 (witnessData witness152) scaled152.toList = true :=
  Eq.refl true
private theorem marginRaw152 : marginCheck 13 (adjData adj152) scaled152.toList = true :=
  Eq.refl true
private theorem increasingRaw152 : increasing (vertices152.toList.map (vertexKey code152)) = true :=
  Eq.refl true
private theorem edgesRaw152 : ((orderedEdges code152) == edges152) = true :=
  Eq.refl true
private theorem adjRaw152 :
    ((predecessorsFrom code152 vertices152 edges152).toList == adj152.toList) = true :=
  Eq.refl true

private theorem adjChecked152 :
    (letI := codeOrder code152; indexedPredecessors code152.graph) = adj152 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code152 vertices152 increasingRaw152,
    beq_iff_eq.mp edgesRaw152]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw152)

private theorem strict152 :
    4 * codeD code152 < (Fintype.card code152.Vertex - 6) * codeC code152 :=
  MostafaFinal.strict_of_compact code152 adj152 witness152 scaled152 4
    adjChecked152.symm bfsRaw152 scoresRaw152 marginRaw152

private theorem decoded152 : decodeKey 4 [17, 289, 289, 561, 821] = some code152 := by
  have hserial : serialCode code152 = [17, 289, 289, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code152 (by decide) (by decide +kernel)

private def code153 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 2, 4].get⟩
private def adj153 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [8, 9, 12], [2, 3], [3, 8], [5, 7], [5, 10], [9, 11], [10, 12], [5, 11]]
private def witness153 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled153 : Vector Nat 13 := #v[0, 22, 41, 71, 24, 66, 24, 72, 70, 18, 2, 2, 18]
private def vertices153 : Vector code153.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code153.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code153.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code153.extra 4))⟩]
private def edges153 : List (code153.Vertex × code153.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code153.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code153.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code153.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code153.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw153 : bfsCheck 13 (adjData adj153) (witnessData witness153) = true :=
  Eq.refl true
private theorem scoresRaw153 : scoresCheck 13 2 (witnessData witness153) scaled153.toList = true :=
  Eq.refl true
private theorem marginRaw153 : marginCheck 13 (adjData adj153) scaled153.toList = true :=
  Eq.refl true
private theorem increasingRaw153 : increasing (vertices153.toList.map (vertexKey code153)) = true :=
  Eq.refl true
private theorem edgesRaw153 : ((orderedEdges code153) == edges153) = true :=
  Eq.refl true
private theorem adjRaw153 :
    ((predecessorsFrom code153 vertices153 edges153).toList == adj153.toList) = true :=
  Eq.refl true

private theorem adjChecked153 :
    (letI := codeOrder code153; indexedPredecessors code153.graph) = adj153 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code153 vertices153 increasingRaw153,
    beq_iff_eq.mp edgesRaw153]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw153)

private theorem strict153 :
    4 * codeD code153 < (Fintype.card code153.Vertex - 6) * codeC code153 :=
  MostafaFinal.strict_of_compact code153 adj153 witness153 scaled153 2
    adjChecked153.symm bfsRaw153 scoresRaw153 marginRaw153

private theorem decoded153 : decodeKey 4 [17, 289, 289, 562, 820] = some code153 := by
  have hserial : serialCode code153 = [17, 289, 289, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code153 (by decide) (by decide +kernel)

private def code154 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 3, 3].get⟩
private def adj154 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [9, 10, 12], [2, 3], [3, 8], [7, 9], [5, 8], [5, 11], [10, 12], [5, 11]]
private def witness154 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (8, 2), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (8, 4), (6, 2), (7, 2), (2, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled154 : Vector Nat 13 := #v[0, 44, 82, 142, 48, 110, 48, 144, 140, 128, 20, 2, 20]
private def vertices154 : Vector code154.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code154.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code154.extra 4))⟩]
private def edges154 : List (code154.Vertex × code154.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code154.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code154.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code154.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code154.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code154.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw154 : bfsCheck 13 (adjData adj154) (witnessData witness154) = true :=
  Eq.refl true
private theorem scoresRaw154 : scoresCheck 13 4 (witnessData witness154) scaled154.toList = true :=
  Eq.refl true
private theorem marginRaw154 : marginCheck 13 (adjData adj154) scaled154.toList = true :=
  Eq.refl true
private theorem increasingRaw154 : increasing (vertices154.toList.map (vertexKey code154)) = true :=
  Eq.refl true
private theorem edgesRaw154 : ((orderedEdges code154) == edges154) = true :=
  Eq.refl true
private theorem adjRaw154 :
    ((predecessorsFrom code154 vertices154 edges154).toList == adj154.toList) = true :=
  Eq.refl true

private theorem adjChecked154 :
    (letI := codeOrder code154; indexedPredecessors code154.graph) = adj154 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code154 vertices154 increasingRaw154,
    beq_iff_eq.mp edgesRaw154]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw154)

private theorem strict154 :
    4 * codeD code154 < (Fintype.card code154.Vertex - 6) * codeC code154 :=
  MostafaFinal.strict_of_compact code154 adj154 witness154 scaled154 4
    adjChecked154.symm bfsRaw154 scoresRaw154 marginRaw154

private theorem decoded154 : decodeKey 4 [17, 289, 289, 563, 819] = some code154 := by
  have hserial : serialCode code154 = [17, 289, 289, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code154 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 293, 560, 819],
  [17, 289, 289, 560, 822],
  [17, 289, 289, 561, 821],
  [17, 289, 289, 562, 820],
  [17, 289, 289, 563, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code150, code151, code152, code153, code154] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded150, decoded151, decoded152, decoded153, decoded154]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict150
  · exact strict151
  · exact strict152
  · exact strict153
  · exact strict154

end ScoreK4From0150To0155
