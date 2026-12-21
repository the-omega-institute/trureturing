/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0050To0055
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for five six-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK6From0050To0055

private def code50 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 1, 0, 1, 1].get⟩
private def adj50 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 7], [1, 4], [2, 3, 6], [7, 8, 9], [4, 8, 9], [2, 5], [5, 6], [5, 6]]
private def witness50 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 3), (2, 1), (4, 3), (3, 3), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (0, 1), (3, 3), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled50 : Vector Nat 10 := #v[0, 0, 74, 48, 110, 31, 63, 30, 11, 11]
private def vertices50 : Vector code50.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code50.extra 6))⟩]
private def edges50 : List (code50.Vertex × code50.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code50.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code50.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw50 : bfsCheck 10 (adjData adj50) (witnessData witness50) = true :=
  Eq.refl true
private theorem scoresRaw50 : scoresCheck 10 6 (witnessData witness50) scaled50.toList = true :=
  Eq.refl true
private theorem marginRaw50 : marginCheck 10 (adjData adj50) scaled50.toList = true :=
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
  MostafaFinal.strict_of_compact code50 adj50 witness50 scaled50 6
    adjChecked50.symm bfsRaw50 scoresRaw50 marginRaw50

private theorem decoded50 : decodeKey 6 [32, 305, 560, 577, 848, 1105, 1105] = some code50 := by
  have hserial : serialCode code50 = [32, 305, 560, 577, 848, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code50 (by decide) (by decide +kernel)

private def code51 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 1, 0, 0, 0, 2].get⟩
private def adj51 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 6, 7], [2, 6, 8], [4, 5, 9], [2, 4], [5, 9], [6, 8]]
private def witness51 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (2, 2), (3, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1)]]
private def scaled51 : Vector Nat 10 := #v[0, 0, 20, 16, 32, 18, 23, 12, 3, 4]
private def vertices51 : Vector code51.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code51.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code51.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code51.extra 6))⟩]
private def edges51 : List (code51.Vertex × code51.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code51.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code51.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code51.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code51.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code51.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code51.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw51 : bfsCheck 10 (adjData adj51) (witnessData witness51) = true :=
  Eq.refl true
private theorem scoresRaw51 : scoresCheck 10 2 (witnessData witness51) scaled51.toList = true :=
  Eq.refl true
private theorem marginRaw51 : marginCheck 10 (adjData adj51) scaled51.toList = true :=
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
  MostafaFinal.strict_of_compact code51 adj51 witness51 scaled51 2
    adjChecked51.symm bfsRaw51 scoresRaw51 marginRaw51

private theorem decoded51 : decodeKey 6 [32, 305, 561, 576, 848, 1104, 1106] = some code51 := by
  have hserial : serialCode code51 = [32, 305, 561, 576, 848, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code51 (by decide) (by decide +kernel)

private def code52 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 1, 0, 0, 1, 1].get⟩
private def adj52 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 6, 7], [2, 8, 9], [4, 8, 9], [2, 4], [5, 6], [5, 6]]
private def witness52 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (5, 3), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (4, 3), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 3), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (5, 3), (1, 1), (4, 3), (3, 3), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1)], #v[(4, 3), (3, 1), (3, 3), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 2), (0, 1)]]
private def scaled52 : Vector Nat 10 := #v[0, 0, 66, 48, 100, 41, 57, 46, 13, 13]
private def vertices52 : Vector code52.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code52.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code52.extra 6))⟩]
private def edges52 : List (code52.Vertex × code52.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code52.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code52.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code52.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code52.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw52 : bfsCheck 10 (adjData adj52) (witnessData witness52) = true :=
  Eq.refl true
private theorem scoresRaw52 : scoresCheck 10 6 (witnessData witness52) scaled52.toList = true :=
  Eq.refl true
private theorem marginRaw52 : marginCheck 10 (adjData adj52) scaled52.toList = true :=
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
  MostafaFinal.strict_of_compact code52 adj52 witness52 scaled52 6
    adjChecked52.symm bfsRaw52 scoresRaw52 marginRaw52

private theorem decoded52 : decodeKey 6 [32, 305, 561, 576, 848, 1105, 1105] = some code52 := by
  have hserial : serialCode code52 = [32, 305, 561, 576, 848, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code52 (by decide) (by decide +kernel)

private def code53 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 2, 0, 0, 0, 0, 2].get⟩
private def adj53 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 5, 7], [3, 4], [2, 7, 8], [4, 6, 9], [6, 9], [7, 8]]
private def witness53 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (4, 3)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 3), (5, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (3, 3)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 3), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 3), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 3), (3, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(3, 1), (6, 3), (2, 1), (5, 3), (3, 3), (4, 3), (1, 1), (2, 2), (0, 1), (1, 1)], #v[(4, 3), (5, 1), (3, 3), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (1, 1), (0, 1)]]
private def scaled53 : Vector Nat 10 := #v[0, 0, 68, 48, 118, 84, 45, 63, 7, 11]
private def vertices53 : Vector code53.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code53.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code53.extra 6))⟩]
private def edges53 : List (code53.Vertex × code53.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code53.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code53.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code53.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code53.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code53.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw53 : bfsCheck 10 (adjData adj53) (witnessData witness53) = true :=
  Eq.refl true
private theorem scoresRaw53 : scoresCheck 10 6 (witnessData witness53) scaled53.toList = true :=
  Eq.refl true
private theorem marginRaw53 : marginCheck 10 (adjData adj53) scaled53.toList = true :=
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
  MostafaFinal.strict_of_compact code53 adj53 witness53 scaled53 6
    adjChecked53.symm bfsRaw53 scoresRaw53 marginRaw53

private theorem decoded53 : decodeKey 6 [32, 306, 560, 576, 848, 1104, 1106] = some code53 := by
  have hserial : serialCode code53 = [32, 306, 560, 576, 848, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code53 (by decide) (by decide +kernel)

private def code54 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 2, 0, 0, 0, 1, 1].get⟩
private def adj54 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 5, 7], [3, 4], [2, 8, 9], [4, 8, 9], [6, 7], [6, 7]]
private def witness54 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 2)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 2), (0, 1)]]
private def scaled54 : Vector Nat 10 := #v[0, 0, 24, 16, 40, 28, 9, 17, 1, 1]
private def vertices54 : Vector code54.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code54.extra 6))⟩]
private def edges54 : List (code54.Vertex × code54.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code54.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code54.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code54.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code54.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw54 : bfsCheck 10 (adjData adj54) (witnessData witness54) = true :=
  Eq.refl true
private theorem scoresRaw54 : scoresCheck 10 2 (witnessData witness54) scaled54.toList = true :=
  Eq.refl true
private theorem marginRaw54 : marginCheck 10 (adjData adj54) scaled54.toList = true :=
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

private theorem decoded54 : decodeKey 6 [32, 306, 560, 576, 848, 1105, 1105] = some code54 := by
  have hserial : serialCode code54 = [32, 306, 560, 576, 848, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code54 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 305, 560, 577, 848, 1105, 1105],
  [32, 305, 561, 576, 848, 1104, 1106],
  [32, 305, 561, 576, 848, 1105, 1105],
  [32, 306, 560, 576, 848, 1104, 1106],
  [32, 306, 560, 576, 848, 1105, 1105]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code50, code51, code52, code53, code54] := by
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

end ScoreK6From0050To0055
