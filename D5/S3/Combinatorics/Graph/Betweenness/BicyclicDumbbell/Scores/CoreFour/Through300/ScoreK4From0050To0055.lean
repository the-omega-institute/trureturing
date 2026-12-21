/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0050To0055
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

namespace ScoreK4From0050To0055

private def code50 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 0, 6].get⟩
private def adj50 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 6, 11], [1, 5], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness50 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled50 : Vector Nat 12 := #v[0, 28, 58, 66, 2, 8, 26, 16, 6, 6, 16, 26]
private def vertices50 : Vector code50.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code50.extra 4))⟩]
private def edges50 : List (code50.Vertex × code50.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw50 : bfsCheck 12 (adjData adj50) (witnessData witness50) = true :=
  Eq.refl true
private theorem scoresRaw50 : scoresCheck 12 2 (witnessData witness50) scaled50.toList = true :=
  Eq.refl true
private theorem marginRaw50 : marginCheck 12 (adjData adj50) scaled50.toList = true :=
  Eq.refl true
private theorem increasingRaw50 : increasing (vertices50.toList.map (vertexKey code50)) = true :=
  Eq.refl true
private theorem edgesRaw50 : ((orderedEdges code50) == edges50) = true :=
  Eq.refl true
private theorem adjRaw50 :
    ((predecessorsFrom code50 vertices50 edges50).toList == adj50.toList) = true :=
  Eq.refl true

private theorem adjChecked50 :
    (letI := codeOrder code50; indexedPredecessors code50.graph) = adj50 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code50 vertices50 increasingRaw50,
    beq_iff_eq.mp edgesRaw50]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw50)

private theorem strict50 :
    4 * codeD code50 < (Fintype.card code50.Vertex - 6) * codeC code50 :=
  MostafaFinal.strict_of_compact code50 adj50 witness50 scaled50 2
    adjChecked50.symm bfsRaw50 scoresRaw50 marginRaw50

private theorem decoded50 : decodeKey 4 [16, 288, 290, 560, 822] = some code50 := by
  have hserial : serialCode code50 = [16, 288, 290, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code50 (by decide) (by decide +kernel)

private def code51 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 1, 5].get⟩
private def adj51 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 6], [6, 7, 11], [1, 5], [2, 4], [2, 3], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness51 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (7, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled51 : Vector Nat 12 := #v[0, 56, 116, 128, 4, 16, 120, 44, 20, 8, 20, 44]
private def vertices51 : Vector code51.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code51.extra 4))⟩]
private def edges51 : List (code51.Vertex × code51.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw51 : bfsCheck 12 (adjData adj51) (witnessData witness51) = true :=
  Eq.refl true
private theorem scoresRaw51 : scoresCheck 12 4 (witnessData witness51) scaled51.toList = true :=
  Eq.refl true
private theorem marginRaw51 : marginCheck 12 (adjData adj51) scaled51.toList = true :=
  Eq.refl true
private theorem increasingRaw51 : increasing (vertices51.toList.map (vertexKey code51)) = true :=
  Eq.refl true
private theorem edgesRaw51 : ((orderedEdges code51) == edges51) = true :=
  Eq.refl true
private theorem adjRaw51 :
    ((predecessorsFrom code51 vertices51 edges51).toList == adj51.toList) = true :=
  Eq.refl true

private theorem adjChecked51 :
    (letI := codeOrder code51; indexedPredecessors code51.graph) = adj51 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code51 vertices51 increasingRaw51,
    beq_iff_eq.mp edgesRaw51]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw51)

private theorem strict51 :
    4 * codeD code51 < (Fintype.card code51.Vertex - 6) * codeC code51 :=
  MostafaFinal.strict_of_compact code51 adj51 witness51 scaled51 4
    adjChecked51.symm bfsRaw51 scoresRaw51 marginRaw51

private theorem decoded51 : decodeKey 4 [16, 288, 290, 561, 821] = some code51 := by
  have hserial : serialCode code51 = [16, 288, 290, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code51 (by decide) (by decide +kernel)

private def code52 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 2, 4].get⟩
private def adj52 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 6], [7, 8, 11], [1, 5], [2, 4], [2, 7], [3, 6], [3, 9], [8, 10], [9, 11], [3, 10]]
private def witness52 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled52 : Vector Nat 12 := #v[0, 28, 58, 58, 2, 8, 60, 60, 16, 2, 2, 16]
private def vertices52 : Vector code52.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code52.extra 4))⟩]
private def edges52 : List (code52.Vertex × code52.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw52 : bfsCheck 12 (adjData adj52) (witnessData witness52) = true :=
  Eq.refl true
private theorem scoresRaw52 : scoresCheck 12 2 (witnessData witness52) scaled52.toList = true :=
  Eq.refl true
private theorem marginRaw52 : marginCheck 12 (adjData adj52) scaled52.toList = true :=
  Eq.refl true
private theorem increasingRaw52 : increasing (vertices52.toList.map (vertexKey code52)) = true :=
  Eq.refl true
private theorem edgesRaw52 : ((orderedEdges code52) == edges52) = true :=
  Eq.refl true
private theorem adjRaw52 :
    ((predecessorsFrom code52 vertices52 edges52).toList == adj52.toList) = true :=
  Eq.refl true

private theorem adjChecked52 :
    (letI := codeOrder code52; indexedPredecessors code52.graph) = adj52 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code52 vertices52 increasingRaw52,
    beq_iff_eq.mp edgesRaw52]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw52)

private theorem strict52 :
    4 * codeD code52 < (Fintype.card code52.Vertex - 6) * codeC code52 :=
  MostafaFinal.strict_of_compact code52 adj52 witness52 scaled52 2
    adjChecked52.symm bfsRaw52 scoresRaw52 marginRaw52

private theorem decoded52 : decodeKey 4 [16, 288, 290, 562, 820] = some code52 := by
  have hserial : serialCode code52 = [16, 288, 290, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code52 (by decide) (by decide +kernel)

private def code53 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 3, 3].get⟩
private def adj53 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 6], [8, 9, 11], [1, 5], [2, 4], [2, 7], [6, 8], [3, 7], [3, 10], [9, 11], [3, 10]]
private def witness53 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(3, 2), (2, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (8, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled53 : Vector Nat 12 := #v[0, 56, 116, 98, 4, 16, 120, 120, 112, 18, 2, 18]
private def vertices53 : Vector code53.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code53.extra 4))⟩]
private def edges53 : List (code53.Vertex × code53.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code53.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code53.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code53.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw53 : bfsCheck 12 (adjData adj53) (witnessData witness53) = true :=
  Eq.refl true
private theorem scoresRaw53 : scoresCheck 12 4 (witnessData witness53) scaled53.toList = true :=
  Eq.refl true
private theorem marginRaw53 : marginCheck 12 (adjData adj53) scaled53.toList = true :=
  Eq.refl true
private theorem increasingRaw53 : increasing (vertices53.toList.map (vertexKey code53)) = true :=
  Eq.refl true
private theorem edgesRaw53 : ((orderedEdges code53) == edges53) = true :=
  Eq.refl true
private theorem adjRaw53 :
    ((predecessorsFrom code53 vertices53 edges53).toList == adj53.toList) = true :=
  Eq.refl true

private theorem adjChecked53 :
    (letI := codeOrder code53; indexedPredecessors code53.graph) = adj53 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code53 vertices53 increasingRaw53,
    beq_iff_eq.mp edgesRaw53]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw53)

private theorem strict53 :
    4 * codeD code53 < (Fintype.card code53.Vertex - 6) * codeC code53 :=
  MostafaFinal.strict_of_compact code53 adj53 witness53 scaled53 4
    adjChecked53.symm bfsRaw53 scoresRaw53 marginRaw53

private theorem decoded53 : decodeKey 4 [16, 288, 290, 563, 819] = some code53 := by
  have hserial : serialCode code53 = [16, 288, 290, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code53 (by decide) (by decide +kernel)

private def code54 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 0, 5].get⟩
private def adj54 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 7, 11], [1, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness54 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled54 : Vector Nat 12 := #v[0, 34, 64, 64, 4, 2, 14, 22, 10, 4, 10, 22]
private def vertices54 : Vector code54.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code54.extra 4))⟩]
private def edges54 : List (code54.Vertex × code54.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw54 : bfsCheck 12 (adjData adj54) (witnessData witness54) = true :=
  Eq.refl true
private theorem scoresRaw54 : scoresCheck 12 2 (witnessData witness54) scaled54.toList = true :=
  Eq.refl true
private theorem marginRaw54 : marginCheck 12 (adjData adj54) scaled54.toList = true :=
  Eq.refl true
private theorem increasingRaw54 : increasing (vertices54.toList.map (vertexKey code54)) = true :=
  Eq.refl true
private theorem edgesRaw54 : ((orderedEdges code54) == edges54) = true :=
  Eq.refl true
private theorem adjRaw54 :
    ((predecessorsFrom code54 vertices54 edges54).toList == adj54.toList) = true :=
  Eq.refl true

private theorem adjChecked54 :
    (letI := codeOrder code54; indexedPredecessors code54.graph) = adj54 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code54 vertices54 increasingRaw54,
    beq_iff_eq.mp edgesRaw54]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw54)

private theorem strict54 :
    4 * codeD code54 < (Fintype.card code54.Vertex - 6) * codeC code54 :=
  MostafaFinal.strict_of_compact code54 adj54 witness54 scaled54 2
    adjChecked54.symm bfsRaw54 scoresRaw54 marginRaw54

private theorem decoded54 : decodeKey 4 [16, 288, 291, 560, 821] = some code54 := by
  have hserial : serialCode code54 = [16, 288, 291, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code54 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 290, 560, 822],
  [16, 288, 290, 561, 821],
  [16, 288, 290, 562, 820],
  [16, 288, 290, 563, 819],
  [16, 288, 291, 560, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code50, code51, code52, code53, code54] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded50, decoded51, decoded52, decoded53, decoded54]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict50
  · exact strict51
  · exact strict52
  · exact strict53
  · exact strict54

end ScoreK4From0050To0055
