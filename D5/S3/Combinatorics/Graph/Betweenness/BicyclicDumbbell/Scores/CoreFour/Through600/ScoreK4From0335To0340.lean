/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0335To0340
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

namespace ScoreK4From0335To0340

private def code335 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 1, 6].get⟩
private def adj335 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 7, 8], [8, 9, 14], [1, 5], [4, 6], [5, 7], [2, 6], [2, 3], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness335 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled335 : Vector Nat 15 := #v[0, 54, 103, 102, 15, 5, 12, 29, 98, 38, 22, 6, 6, 22, 38]
private def vertices335 : Vector code335.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code335.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code335.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code335.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code335.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code335.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code335.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code335.extra 4))⟩]
private def edges335 : List (code335.Vertex × code335.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code335.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code335.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code335.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code335.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code335.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code335.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code335.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code335.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code335.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code335.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code335.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code335.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code335.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code335.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code335.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code335.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code335.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code335.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw335 : bfsCheck 15 (adjData adj335) (witnessData witness335) = true :=
  Eq.refl true
private theorem scoresRaw335 : scoresCheck 15 2 (witnessData witness335) scaled335.toList = true :=
  Eq.refl true
private theorem marginRaw335 : marginCheck 15 (adjData adj335) scaled335.toList = true :=
  Eq.refl true
private theorem increasingRaw335 : increasing (vertices335.toList.map (vertexKey code335)) = true :=
  Eq.refl true
private theorem edgesRaw335 : ((orderedEdges code335) == edges335) = true :=
  Eq.refl true
private theorem adjRaw335 :
    ((predecessorsFrom code335 vertices335 edges335).toList == adj335.toList) = true :=
  Eq.refl true

private theorem adjChecked335 :
    (letI := codeOrder code335; indexedPredecessors code335.graph) = adj335 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code335 vertices335 increasingRaw335,
    beq_iff_eq.mp edgesRaw335]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw335)

private theorem strict335 :
    4 * codeD code335 < (Fintype.card code335.Vertex - 6) * codeC code335 :=
  MostafaFinal.strict_of_compact code335 adj335 witness335 scaled335 2
    adjChecked335.symm bfsRaw335 scoresRaw335 marginRaw335

private theorem decoded335 : decodeKey 4 [16, 288, 292, 561, 822] = some code335 := by
  have hserial : serialCode code335 = [16, 288, 292, 561, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code335 (by decide) (by decide +kernel)

private def code336 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 2, 5].get⟩
private def adj336 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 7, 8], [9, 10, 14], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [3, 8], [3, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness336 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(4, 2), (3, 2), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (8, 2), (9, 4), (8, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled336 : Vector Nat 15 := #v[0, 108, 206, 188, 30, 10, 24, 58, 196, 192, 62, 26, 8, 26, 62]
private def vertices336 : Vector code336.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code336.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code336.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code336.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code336.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code336.extra 4))⟩]
private def edges336 : List (code336.Vertex × code336.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code336.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code336.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code336.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code336.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code336.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code336.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code336.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code336.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code336.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code336.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code336.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code336.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code336.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code336.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code336.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code336.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw336 : bfsCheck 15 (adjData adj336) (witnessData witness336) = true :=
  Eq.refl true
private theorem scoresRaw336 : scoresCheck 15 4 (witnessData witness336) scaled336.toList = true :=
  Eq.refl true
private theorem marginRaw336 : marginCheck 15 (adjData adj336) scaled336.toList = true :=
  Eq.refl true
private theorem increasingRaw336 : increasing (vertices336.toList.map (vertexKey code336)) = true :=
  Eq.refl true
private theorem edgesRaw336 : ((orderedEdges code336) == edges336) = true :=
  Eq.refl true
private theorem adjRaw336 :
    ((predecessorsFrom code336 vertices336 edges336).toList == adj336.toList) = true :=
  Eq.refl true

private theorem adjChecked336 :
    (letI := codeOrder code336; indexedPredecessors code336.graph) = adj336 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code336 vertices336 increasingRaw336,
    beq_iff_eq.mp edgesRaw336]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw336)

private theorem strict336 :
    4 * codeD code336 < (Fintype.card code336.Vertex - 6) * codeC code336 :=
  MostafaFinal.strict_of_compact code336 adj336 witness336 scaled336 4
    adjChecked336.symm bfsRaw336 scoresRaw336 marginRaw336

private theorem decoded336 : decodeKey 4 [16, 288, 292, 562, 821] = some code336 := by
  have hserial : serialCode code336 = [16, 288, 292, 562, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code336 (by decide) (by decide +kernel)

private def code337 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 3, 4].get⟩
private def adj337 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 7, 8], [10, 11, 14], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [8, 10], [3, 9], [3, 12], [11, 13], [12, 14], [3, 13]]
private def witness337 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (3, 2), (7, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(4, 2), (3, 2), (2, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 1), (9, 2), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 1), (9, 2), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled337 : Vector Nat 15 := #v[0, 54, 103, 82, 15, 5, 12, 29, 98, 96, 90, 22, 2, 2, 22]
private def vertices337 : Vector code337.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code337.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code337.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code337.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code337.extra 4))⟩]
private def edges337 : List (code337.Vertex × code337.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code337.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code337.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code337.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code337.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code337.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code337.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code337.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code337.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code337.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code337.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code337.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code337.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code337.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code337.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code337.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw337 : bfsCheck 15 (adjData adj337) (witnessData witness337) = true :=
  Eq.refl true
private theorem scoresRaw337 : scoresCheck 15 2 (witnessData witness337) scaled337.toList = true :=
  Eq.refl true
private theorem marginRaw337 : marginCheck 15 (adjData adj337) scaled337.toList = true :=
  Eq.refl true
private theorem increasingRaw337 : increasing (vertices337.toList.map (vertexKey code337)) = true :=
  Eq.refl true
private theorem edgesRaw337 : ((orderedEdges code337) == edges337) = true :=
  Eq.refl true
private theorem adjRaw337 :
    ((predecessorsFrom code337 vertices337 edges337).toList == adj337.toList) = true :=
  Eq.refl true

private theorem adjChecked337 :
    (letI := codeOrder code337; indexedPredecessors code337.graph) = adj337 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code337 vertices337 increasingRaw337,
    beq_iff_eq.mp edgesRaw337]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw337)

private theorem strict337 :
    4 * codeD code337 < (Fintype.card code337.Vertex - 6) * codeC code337 :=
  MostafaFinal.strict_of_compact code337 adj337 witness337 scaled337 2
    adjChecked337.symm bfsRaw337 scoresRaw337 marginRaw337

private theorem decoded337 : decodeKey 4 [16, 288, 292, 563, 820] = some code337 := by
  have hserial : serialCode code337 = [16, 288, 292, 563, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code337 (by decide) (by decide +kernel)

private def code338 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 4, 3].get⟩
private def adj338 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 7, 8], [11, 12, 14], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [8, 10], [9, 11], [3, 10], [3, 13], [12, 14], [3, 13]]
private def witness338 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (7, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (3, 2), (8, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(4, 2), (3, 2), (2, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 1), (9, 2), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (2, 2), (9, 2), (10, 4), (9, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 1), (9, 2), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled338 : Vector Nat 15 := #v[0, 108, 206, 134, 30, 10, 24, 58, 196, 192, 180, 160, 24, 2, 24]
private def vertices338 : Vector code338.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code338.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code338.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code338.extra 4))⟩]
private def edges338 : List (code338.Vertex × code338.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code338.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code338.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code338.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code338.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code338.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code338.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code338.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code338.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code338.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code338.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code338.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code338.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code338.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code338.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw338 : bfsCheck 15 (adjData adj338) (witnessData witness338) = true :=
  Eq.refl true
private theorem scoresRaw338 : scoresCheck 15 4 (witnessData witness338) scaled338.toList = true :=
  Eq.refl true
private theorem marginRaw338 : marginCheck 15 (adjData adj338) scaled338.toList = true :=
  Eq.refl true
private theorem increasingRaw338 : increasing (vertices338.toList.map (vertexKey code338)) = true :=
  Eq.refl true
private theorem edgesRaw338 : ((orderedEdges code338) == edges338) = true :=
  Eq.refl true
private theorem adjRaw338 :
    ((predecessorsFrom code338 vertices338 edges338).toList == adj338.toList) = true :=
  Eq.refl true

private theorem adjChecked338 :
    (letI := codeOrder code338; indexedPredecessors code338.graph) = adj338 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code338 vertices338 increasingRaw338,
    beq_iff_eq.mp edgesRaw338]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw338)

private theorem strict338 :
    4 * codeD code338 < (Fintype.card code338.Vertex - 6) * codeC code338 :=
  MostafaFinal.strict_of_compact code338 adj338 witness338 scaled338 4
    adjChecked338.symm bfsRaw338 scoresRaw338 marginRaw338

private theorem decoded338 : decodeKey 4 [16, 288, 292, 564, 819] = some code338 := by
  have hserial : serialCode code338 = [16, 288, 292, 564, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code338 (by decide) (by decide +kernel)

private def code339 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 0, 6].get⟩
private def adj339 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 9, 14], [1, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]
private def witness339 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled339 : Vector Nat 15 := #v[0, 30, 54, 51, 12, 4, 3, 10, 18, 19, 11, 3, 3, 11, 19]
private def vertices339 : Vector code339.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code339.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code339.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code339.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code339.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code339.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code339.extra 4))⟩]
private def edges339 : List (code339.Vertex × code339.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code339.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code339.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code339.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code339.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code339.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code339.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code339.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code339.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code339.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code339.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code339.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code339.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code339.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code339.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code339.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code339.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code339.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw339 : bfsCheck 15 (adjData adj339) (witnessData witness339) = true :=
  Eq.refl true
private theorem scoresRaw339 : scoresCheck 15 1 (witnessData witness339) scaled339.toList = true :=
  Eq.refl true
private theorem marginRaw339 : marginCheck 15 (adjData adj339) scaled339.toList = true :=
  Eq.refl true
private theorem increasingRaw339 : increasing (vertices339.toList.map (vertexKey code339)) = true :=
  Eq.refl true
private theorem edgesRaw339 : ((orderedEdges code339) == edges339) = true :=
  Eq.refl true
private theorem adjRaw339 :
    ((predecessorsFrom code339 vertices339 edges339).toList == adj339.toList) = true :=
  Eq.refl true

private theorem adjChecked339 :
    (letI := codeOrder code339; indexedPredecessors code339.graph) = adj339 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code339 vertices339 increasingRaw339,
    beq_iff_eq.mp edgesRaw339]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw339)

private theorem strict339 :
    4 * codeD code339 < (Fintype.card code339.Vertex - 6) * codeC code339 :=
  MostafaFinal.strict_of_compact code339 adj339 witness339 scaled339 1
    adjChecked339.symm bfsRaw339 scoresRaw339 marginRaw339

private theorem decoded339 : decodeKey 4 [16, 288, 293, 560, 822] = some code339 := by
  have hserial : serialCode code339 = [16, 288, 293, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code339 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 292, 561, 822],
  [16, 288, 292, 562, 821],
  [16, 288, 292, 563, 820],
  [16, 288, 292, 564, 819],
  [16, 288, 293, 560, 822]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code335, code336, code337, code338, code339] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded335, decoded336, decoded337, decoded338, decoded339]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict335
  · exact strict336
  · exact strict337
  · exact strict338
  · exact strict339

end ScoreK4From0335To0340
