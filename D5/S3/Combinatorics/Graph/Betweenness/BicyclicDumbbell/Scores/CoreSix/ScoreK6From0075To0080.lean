/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0075To0080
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

namespace ScoreK6From0075To0080

private def code75 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 2, 0, 1].get⟩
private def adj75 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 7], [2, 8, 9], [3, 6, 9], [2, 5], [3, 8], [4, 7], [4, 5]]
private def witness75 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled75 : Vector Nat 10 := #v[0, 0, 20, 22, 18, 23, 12, 7, 9, 5]
private def vertices75 : Vector code75.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code75.extra 6))⟩]
private def edges75 : List (code75.Vertex × code75.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code75.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code75.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw75 : bfsCheck 10 (adjData adj75) (witnessData witness75) = true :=
  Eq.refl true
private theorem scoresRaw75 : scoresCheck 10 2 (witnessData witness75) scaled75.toList = true :=
  Eq.refl true
private theorem marginRaw75 : marginCheck 10 (adjData adj75) scaled75.toList = true :=
  Eq.refl true
private theorem increasingRaw75 : increasing (vertices75.toList.map (vertexKey code75)) = true :=
  Eq.refl true
private theorem edgesRaw75 : ((orderedEdges code75) == edges75) = true :=
  Eq.refl true
private theorem adjRaw75 :
    ((predecessorsFrom code75 vertices75 edges75).toList == adj75.toList) = true :=
  Eq.refl true

private theorem adjChecked75 :
    (letI := codeOrder code75; indexedPredecessors code75.graph) = adj75 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code75 vertices75 increasingRaw75,
    beq_iff_eq.mp edgesRaw75]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw75)

private theorem strict75 :
    4 * codeD code75 < (Fintype.card code75.Vertex - 6) * codeC code75 :=
  MostafaFinal.strict_of_compact code75 adj75 witness75 scaled75 2
    adjChecked75.symm bfsRaw75 scoresRaw75 marginRaw75

private theorem decoded75 : decodeKey 6 [32, 304, 576, 593, 834, 848, 1105] = some code75 := by
  have hserial : serialCode code75 = [32, 304, 576, 593, 834, 848, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code75 (by decide) (by decide +kernel)

private def code76 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 2, 1, 0].get⟩
private def adj76 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 7, 9], [2, 5, 8], [4, 6, 9], [2, 5], [3, 8], [4, 7], [3, 5]]
private def witness76 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 3), (1, 1), (5, 3), (2, 1), (3, 2), (2, 1), (4, 1), (3, 1), (4, 2)], #v[(6, 3), (0, 1), (5, 3), (1, 1), (4, 2), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(1, 1), (5, 3), (0, 1), (4, 3), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(5, 3), (1, 1), (4, 3), (0, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (1, 1), (2, 2), (2, 1), (1, 1), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 3), (3, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (3, 2)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1)]]
private def scaled76 : Vector Nat 10 := #v[0, 0, 56, 62, 74, 71, 20, 29, 39, 51]
private def vertices76 : Vector code76.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code76.extra 5))⟩]
private def edges76 : List (code76.Vertex × code76.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code76.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code76.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw76 : bfsCheck 10 (adjData adj76) (witnessData witness76) = true :=
  Eq.refl true
private theorem scoresRaw76 : scoresCheck 10 6 (witnessData witness76) scaled76.toList = true :=
  Eq.refl true
private theorem marginRaw76 : marginCheck 10 (adjData adj76) scaled76.toList = true :=
  Eq.refl true
private theorem increasingRaw76 : increasing (vertices76.toList.map (vertexKey code76)) = true :=
  Eq.refl true
private theorem edgesRaw76 : ((orderedEdges code76) == edges76) = true :=
  Eq.refl true
private theorem adjRaw76 :
    ((predecessorsFrom code76 vertices76 edges76).toList == adj76.toList) = true :=
  Eq.refl true

private theorem adjChecked76 :
    (letI := codeOrder code76; indexedPredecessors code76.graph) = adj76 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code76 vertices76 increasingRaw76,
    beq_iff_eq.mp edgesRaw76]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw76)

private theorem strict76 :
    4 * codeD code76 < (Fintype.card code76.Vertex - 6) * codeC code76 :=
  MostafaFinal.strict_of_compact code76 adj76 witness76 scaled76 6
    adjChecked76.symm bfsRaw76 scoresRaw76 marginRaw76

private theorem decoded76 : decodeKey 6 [32, 304, 576, 593, 834, 849, 1104] = some code76 := by
  have hserial : serialCode code76 = [32, 304, 576, 593, 834, 849, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code76 (by decide) (by decide +kernel)

private def code77 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 3, 0, 0].get⟩
private def adj77 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 7], [2, 5, 9], [3, 4, 6], [2, 5], [3, 8], [7, 9], [4, 8]]
private def witness77 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (3, 2), (2, 1), (5, 3), (4, 1), (3, 1)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 2), (2, 1), (1, 1)], #v[(3, 2), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 3), (3, 2)], #v[(5, 3), (2, 1), (4, 3), (1, 1), (3, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 3), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled77 : Vector Nat 10 := #v[0, 0, 56, 76, 75, 81, 22, 23, 19, 32]
private def vertices77 : Vector code77.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩]
private def edges77 : List (code77.Vertex × code77.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw77 : bfsCheck 10 (adjData adj77) (witnessData witness77) = true :=
  Eq.refl true
private theorem scoresRaw77 : scoresCheck 10 6 (witnessData witness77) scaled77.toList = true :=
  Eq.refl true
private theorem marginRaw77 : marginCheck 10 (adjData adj77) scaled77.toList = true :=
  Eq.refl true
private theorem increasingRaw77 : increasing (vertices77.toList.map (vertexKey code77)) = true :=
  Eq.refl true
private theorem edgesRaw77 : ((orderedEdges code77) == edges77) = true :=
  Eq.refl true
private theorem adjRaw77 :
    ((predecessorsFrom code77 vertices77 edges77).toList == adj77.toList) = true :=
  Eq.refl true

private theorem adjChecked77 :
    (letI := codeOrder code77; indexedPredecessors code77.graph) = adj77 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code77 vertices77 increasingRaw77,
    beq_iff_eq.mp edgesRaw77]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw77)

private theorem strict77 :
    4 * codeD code77 < (Fintype.card code77.Vertex - 6) * codeC code77 :=
  MostafaFinal.strict_of_compact code77 adj77 witness77 scaled77 6
    adjChecked77.symm bfsRaw77 scoresRaw77 marginRaw77

private theorem decoded77 : decodeKey 6 [32, 304, 576, 593, 835, 848, 1104] = some code77 := by
  have hserial : serialCode code77 = [32, 304, 576, 593, 835, 848, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code77 (by decide) (by decide +kernel)

private def code78 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 2, 0, 2, 0].get⟩
private def adj78 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 4, 8], [2, 3, 5], [4, 7, 9], [2, 7], [5, 6], [3, 9], [5, 8]]
private def witness78 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled78 : Vector Nat 10 := #v[0, 0, 23, 23, 33, 19, 4, 5, 4, 5]
private def vertices78 : Vector code78.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code78.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code78.extra 5))⟩]
private def edges78 : List (code78.Vertex × code78.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code78.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code78.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code78.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code78.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw78 : bfsCheck 10 (adjData adj78) (witnessData witness78) = true :=
  Eq.refl true
private theorem scoresRaw78 : scoresCheck 10 2 (witnessData witness78) scaled78.toList = true :=
  Eq.refl true
private theorem marginRaw78 : marginCheck 10 (adjData adj78) scaled78.toList = true :=
  Eq.refl true
private theorem increasingRaw78 : increasing (vertices78.toList.map (vertexKey code78)) = true :=
  Eq.refl true
private theorem edgesRaw78 : ((orderedEdges code78) == edges78) = true :=
  Eq.refl true
private theorem adjRaw78 :
    ((predecessorsFrom code78 vertices78 edges78).toList == adj78.toList) = true :=
  Eq.refl true

private theorem adjChecked78 :
    (letI := codeOrder code78; indexedPredecessors code78.graph) = adj78 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code78 vertices78 increasingRaw78,
    beq_iff_eq.mp edgesRaw78]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw78)

private theorem strict78 :
    4 * codeD code78 < (Fintype.card code78.Vertex - 6) * codeC code78 :=
  MostafaFinal.strict_of_compact code78 adj78 witness78 scaled78 2
    adjChecked78.symm bfsRaw78 scoresRaw78 marginRaw78

private theorem decoded78 : decodeKey 6 [32, 304, 576, 594, 832, 850, 1104] = some code78 := by
  have hserial : serialCode code78 = [32, 304, 576, 594, 832, 850, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code78 (by decide) (by decide +kernel)

private def code79 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 2, 1, 1, 0].get⟩
private def adj79 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 8, 9], [2, 5, 8], [4, 7, 9], [2, 7], [5, 6], [3, 4], [3, 5]]
private def witness79 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (5, 2), (4, 1), (2, 1), (2, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1)]]
private def scaled79 : Vector Nat 10 := #v[0, 0, 22, 18, 28, 20, 4, 6, 14, 10]
private def vertices79 : Vector code79.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code79.extra 5))⟩]
private def edges79 : List (code79.Vertex × code79.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code79.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code79.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw79 : bfsCheck 10 (adjData adj79) (witnessData witness79) = true :=
  Eq.refl true
private theorem scoresRaw79 : scoresCheck 10 2 (witnessData witness79) scaled79.toList = true :=
  Eq.refl true
private theorem marginRaw79 : marginCheck 10 (adjData adj79) scaled79.toList = true :=
  Eq.refl true
private theorem increasingRaw79 : increasing (vertices79.toList.map (vertexKey code79)) = true :=
  Eq.refl true
private theorem edgesRaw79 : ((orderedEdges code79) == edges79) = true :=
  Eq.refl true
private theorem adjRaw79 :
    ((predecessorsFrom code79 vertices79 edges79).toList == adj79.toList) = true :=
  Eq.refl true

private theorem adjChecked79 :
    (letI := codeOrder code79; indexedPredecessors code79.graph) = adj79 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code79 vertices79 increasingRaw79,
    beq_iff_eq.mp edgesRaw79]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw79)

private theorem strict79 :
    4 * codeD code79 < (Fintype.card code79.Vertex - 6) * codeC code79 :=
  MostafaFinal.strict_of_compact code79 adj79 witness79 scaled79 2
    adjChecked79.symm bfsRaw79 scoresRaw79 marginRaw79

private theorem decoded79 : decodeKey 6 [32, 304, 576, 594, 833, 849, 1104] = some code79 := by
  have hserial : serialCode code79 = [32, 304, 576, 594, 833, 849, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code79 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 304, 576, 593, 834, 848, 1105],
  [32, 304, 576, 593, 834, 849, 1104],
  [32, 304, 576, 593, 835, 848, 1104],
  [32, 304, 576, 594, 832, 850, 1104],
  [32, 304, 576, 594, 833, 849, 1104]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code75, code76, code77, code78, code79] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded75, decoded76, decoded77, decoded78, decoded79]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict75
  · exact strict76
  · exact strict77
  · exact strict78
  · exact strict79

end ScoreK6From0075To0080
