/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0585To0590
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

namespace ScoreK4From0585To0590

private def code585 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 2, 2, 3, 3].get⟩
private def adj585 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 8, 10], [1, 5], [7, 11, 13], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [2, 9], [4, 12], [11, 13], [4, 12]]
private def witness585 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (6, 1), (1, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (6, 1), (4, 1), (0, 1), (5, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (7, 1), (2, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 2), (8, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (8, 2), (3, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 4), (9, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (7, 1), (2, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (7, 1), (5, 1), (1, 1), (6, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (8, 2), (6, 2), (2, 2), (7, 2), (4, 2), (3, 2), (9, 2), (10, 4), (9, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (7, 1), (5, 1), (1, 1), (6, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled585 : Vector Nat 14 := #v[0, 192, 122, 160, 122, 144, 160, 144, 22, 2, 22, 22, 2, 22]
private def vertices585 : Vector code585.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code585.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code585.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code585.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code585.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code585.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code585.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code585.extra 4))⟩]
private def edges585 : List (code585.Vertex × code585.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code585.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code585.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code585.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code585.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code585.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code585.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code585.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code585.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code585.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code585.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code585.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code585.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code585.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code585.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code585.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code585.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code585.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw585 : bfsCheck 14 (adjData adj585) (witnessData witness585) = true :=
  Eq.refl true
private theorem scoresRaw585 : scoresCheck 14 4 (witnessData witness585) scaled585.toList = true :=
  Eq.refl true
private theorem marginRaw585 : marginCheck 14 (adjData adj585) scaled585.toList = true :=
  Eq.refl true
private theorem increasingRaw585 : increasing (vertices585.toList.map (vertexKey code585)) = true :=
  Eq.refl true
private theorem edgesRaw585 : ((orderedEdges code585) == edges585) = true :=
  Eq.refl true
private theorem adjRaw585 :
    ((predecessorsFrom code585 vertices585 edges585).toList == adj585.toList) = true :=
  Eq.refl true

private theorem adjChecked585 :
    (letI := codeOrder code585; indexedPredecessors code585.graph) = adj585 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code585 vertices585 increasingRaw585,
    beq_iff_eq.mp edgesRaw585]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw585)

private theorem strict585 :
    4 * codeD code585 < (Fintype.card code585.Vertex - 6) * codeC code585 :=
  MostafaFinal.strict_of_compact code585 adj585 witness585 scaled585 4
    adjChecked585.symm bfsRaw585 scoresRaw585 marginRaw585

private theorem decoded585 : decodeKey 4 [16, 290, 306, 547, 819] = some code585 := by
  have hserial : serialCode code585 = [16, 290, 306, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code585 (by decide) (by decide +kernel)

private def code586 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 3, 6].get⟩
private def adj586 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 8, 13], [3, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness586 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled586 : Vector Nat 14 := #v[0, 24, 100, 61, 90, 11, 1, 11, 34, 20, 6, 6, 20, 34]
private def vertices586 : Vector code586.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code586.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code586.extra 4))⟩]
private def edges586 : List (code586.Vertex × code586.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code586.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code586.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code586.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code586.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code586.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw586 : bfsCheck 14 (adjData adj586) (witnessData witness586) = true :=
  Eq.refl true
private theorem scoresRaw586 : scoresCheck 14 2 (witnessData witness586) scaled586.toList = true :=
  Eq.refl true
private theorem marginRaw586 : marginCheck 14 (adjData adj586) scaled586.toList = true :=
  Eq.refl true
private theorem increasingRaw586 : increasing (vertices586.toList.map (vertexKey code586)) = true :=
  Eq.refl true
private theorem edgesRaw586 : ((orderedEdges code586) == edges586) = true :=
  Eq.refl true
private theorem adjRaw586 :
    ((predecessorsFrom code586 vertices586 edges586).toList == adj586.toList) = true :=
  Eq.refl true

private theorem adjChecked586 :
    (letI := codeOrder code586; indexedPredecessors code586.graph) = adj586 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code586 vertices586 increasingRaw586,
    beq_iff_eq.mp edgesRaw586]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw586)

private theorem strict586 :
    4 * codeD code586 < (Fintype.card code586.Vertex - 6) * codeC code586 :=
  MostafaFinal.strict_of_compact code586 adj586 witness586 scaled586 2
    adjChecked586.symm bfsRaw586 scoresRaw586 marginRaw586

private theorem decoded586 : decodeKey 4 [17, 288, 304, 547, 822] = some code586 := by
  have hserial : serialCode code586 = [17, 288, 304, 547, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code586 (by decide) (by decide +kernel)

private def code587 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 4, 5].get⟩
private def adj587 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 9, 13], [3, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness587 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled587 : Vector Nat 14 := #v[0, 24, 104, 74, 84, 20, 2, 2, 20, 28, 12, 4, 12, 28]
private def vertices587 : Vector code587.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code587.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code587.extra 4))⟩]
private def edges587 : List (code587.Vertex × code587.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code587.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code587.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code587.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code587.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code587.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code587.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code587.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code587.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code587.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code587.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code587.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw587 : bfsCheck 14 (adjData adj587) (witnessData witness587) = true :=
  Eq.refl true
private theorem scoresRaw587 : scoresCheck 14 2 (witnessData witness587) scaled587.toList = true :=
  Eq.refl true
private theorem marginRaw587 : marginCheck 14 (adjData adj587) scaled587.toList = true :=
  Eq.refl true
private theorem increasingRaw587 : increasing (vertices587.toList.map (vertexKey code587)) = true :=
  Eq.refl true
private theorem edgesRaw587 : ((orderedEdges code587) == edges587) = true :=
  Eq.refl true
private theorem adjRaw587 :
    ((predecessorsFrom code587 vertices587 edges587).toList == adj587.toList) = true :=
  Eq.refl true

private theorem adjChecked587 :
    (letI := codeOrder code587; indexedPredecessors code587.graph) = adj587 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code587 vertices587 increasingRaw587,
    beq_iff_eq.mp edgesRaw587]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw587)

private theorem strict587 :
    4 * codeD code587 < (Fintype.card code587.Vertex - 6) * codeC code587 :=
  MostafaFinal.strict_of_compact code587 adj587 witness587 scaled587 2
    adjChecked587.symm bfsRaw587 scoresRaw587 marginRaw587

private theorem decoded587 : decodeKey 4 [17, 288, 304, 548, 821] = some code587 := by
  have hserial : serialCode code587 = [17, 288, 304, 548, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code587 (by decide) (by decide +kernel)

private def code588 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 3, 5].get⟩
private def adj588 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 9, 13], [2, 4], [3, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]
private def witness588 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (6, 2), (3, 2), (4, 2), (7, 2), (8, 4), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled588 : Vector Nat 14 := #v[0, 48, 200, 122, 168, 168, 22, 2, 22, 56, 24, 8, 24, 56]
private def vertices588 : Vector code588.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code588.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code588.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code588.extra 4))⟩]
private def edges588 : List (code588.Vertex × code588.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code588.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code588.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code588.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code588.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code588.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code588.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code588.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code588.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code588.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code588.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code588.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code588.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw588 : bfsCheck 14 (adjData adj588) (witnessData witness588) = true :=
  Eq.refl true
private theorem scoresRaw588 : scoresCheck 14 4 (witnessData witness588) scaled588.toList = true :=
  Eq.refl true
private theorem marginRaw588 : marginCheck 14 (adjData adj588) scaled588.toList = true :=
  Eq.refl true
private theorem increasingRaw588 : increasing (vertices588.toList.map (vertexKey code588)) = true :=
  Eq.refl true
private theorem edgesRaw588 : ((orderedEdges code588) == edges588) = true :=
  Eq.refl true
private theorem adjRaw588 :
    ((predecessorsFrom code588 vertices588 edges588).toList == adj588.toList) = true :=
  Eq.refl true

private theorem adjChecked588 :
    (letI := codeOrder code588; indexedPredecessors code588.graph) = adj588 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code588 vertices588 increasingRaw588,
    beq_iff_eq.mp edgesRaw588]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw588)

private theorem strict588 :
    4 * codeD code588 < (Fintype.card code588.Vertex - 6) * codeC code588 :=
  MostafaFinal.strict_of_compact code588 adj588 witness588 scaled588 4
    adjChecked588.symm bfsRaw588 scoresRaw588 marginRaw588

private theorem decoded588 : decodeKey 4 [17, 288, 305, 547, 821] = some code588 := by
  have hserial : serialCode code588 = [17, 288, 305, 547, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code588 (by decide) (by decide +kernel)

private def code589 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 4, 4].get⟩
private def adj589 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 9], [5, 10, 13], [2, 4], [3, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [11, 13], [4, 12]]
private def witness589 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled589 : Vector Nat 14 := #v[0, 12, 52, 37, 37, 40, 10, 1, 1, 10, 10, 1, 1, 10]
private def vertices589 : Vector code589.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code589.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code589.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code589.extra 4))⟩]
private def edges589 : List (code589.Vertex × code589.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code589.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code589.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code589.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code589.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code589.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code589.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code589.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code589.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code589.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code589.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code589.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code589.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw589 : bfsCheck 14 (adjData adj589) (witnessData witness589) = true :=
  Eq.refl true
private theorem scoresRaw589 : scoresCheck 14 1 (witnessData witness589) scaled589.toList = true :=
  Eq.refl true
private theorem marginRaw589 : marginCheck 14 (adjData adj589) scaled589.toList = true :=
  Eq.refl true
private theorem increasingRaw589 : increasing (vertices589.toList.map (vertexKey code589)) = true :=
  Eq.refl true
private theorem edgesRaw589 : ((orderedEdges code589) == edges589) = true :=
  Eq.refl true
private theorem adjRaw589 :
    ((predecessorsFrom code589 vertices589 edges589).toList == adj589.toList) = true :=
  Eq.refl true

private theorem adjChecked589 :
    (letI := codeOrder code589; indexedPredecessors code589.graph) = adj589 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code589 vertices589 increasingRaw589,
    beq_iff_eq.mp edgesRaw589]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw589)

private theorem strict589 :
    4 * codeD code589 < (Fintype.card code589.Vertex - 6) * codeC code589 :=
  MostafaFinal.strict_of_compact code589 adj589 witness589 scaled589 1
    adjChecked589.symm bfsRaw589 scoresRaw589 marginRaw589

private theorem decoded589 : decodeKey 4 [17, 288, 305, 548, 820] = some code589 := by
  have hserial : serialCode code589 = [17, 288, 305, 548, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code589 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 290, 306, 547, 819],
  [17, 288, 304, 547, 822],
  [17, 288, 304, 548, 821],
  [17, 288, 305, 547, 821],
  [17, 288, 305, 548, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code585, code586, code587, code588, code589] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded585, decoded586, decoded587, decoded588, decoded589]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict585
  · exact strict586
  · exact strict587
  · exact strict588
  · exact strict589

end ScoreK4From0585To0590
