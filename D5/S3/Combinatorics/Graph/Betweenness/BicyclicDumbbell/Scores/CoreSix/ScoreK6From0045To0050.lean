/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0045To0050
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

namespace ScoreK6From0045To0050

private def code45 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 0, 0, 3].get⟩
private def adj45 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 6], [2, 6, 7], [4, 5, 9], [5, 8], [7, 9], [6, 8]]
private def witness45 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (5, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (3, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled45 : Vector Nat 10 := #v[0, 0, 22, 16, 32, 20, 24, 6, 2, 8]
private def vertices45 : Vector code45.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code45.extra 6))⟩]
private def edges45 : List (code45.Vertex × code45.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code45.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code45.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code45.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw45 : bfsCheck 10 (adjData adj45) (witnessData witness45) = true :=
  Eq.refl true
private theorem scoresRaw45 : scoresCheck 10 2 (witnessData witness45) scaled45.toList = true :=
  Eq.refl true
private theorem marginRaw45 : marginCheck 10 (adjData adj45) scaled45.toList = true :=
  Eq.refl true
private theorem increasingRaw45 : increasing (vertices45.toList.map (vertexKey code45)) = true :=
  Eq.refl true
private theorem edgesRaw45 : ((orderedEdges code45) == edges45) = true :=
  Eq.refl true
private theorem adjRaw45 :
    ((predecessorsFrom code45 vertices45 edges45).toList == adj45.toList) = true :=
  Eq.refl true

private theorem adjChecked45 :
    (letI := codeOrder code45; indexedPredecessors code45.graph) = adj45 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code45 vertices45 increasingRaw45,
    beq_iff_eq.mp edgesRaw45]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw45)

private theorem strict45 :
    4 * codeD code45 < (Fintype.card code45.Vertex - 6) * codeC code45 :=
  MostafaFinal.strict_of_compact code45 adj45 witness45 scaled45 2
    adjChecked45.symm bfsRaw45 scoresRaw45 marginRaw45

private theorem decoded45 : decodeKey 6 [32, 305, 560, 576, 848, 1104, 1107] = some code45 := by
  have hserial : serialCode code45 = [32, 305, 560, 576, 848, 1104, 1107] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code45 (by decide) (by decide +kernel)

private def code46 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 0, 1, 2].get⟩
private def adj46 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 6], [2, 7, 8], [4, 7, 9], [5, 6], [5, 9], [6, 8]]
private def witness46 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled46 : Vector Nat 10 := #v[0, 0, 25, 16, 34, 15, 19, 2, 4, 5]
private def vertices46 : Vector code46.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code46.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code46.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code46.extra 6))⟩]
private def edges46 : List (code46.Vertex × code46.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code46.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code46.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code46.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code46.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code46.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code46.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw46 : bfsCheck 10 (adjData adj46) (witnessData witness46) = true :=
  Eq.refl true
private theorem scoresRaw46 : scoresCheck 10 2 (witnessData witness46) scaled46.toList = true :=
  Eq.refl true
private theorem marginRaw46 : marginCheck 10 (adjData adj46) scaled46.toList = true :=
  Eq.refl true
private theorem increasingRaw46 : increasing (vertices46.toList.map (vertexKey code46)) = true :=
  Eq.refl true
private theorem edgesRaw46 : ((orderedEdges code46) == edges46) = true :=
  Eq.refl true
private theorem adjRaw46 :
    ((predecessorsFrom code46 vertices46 edges46).toList == adj46.toList) = true :=
  Eq.refl true

private theorem adjChecked46 :
    (letI := codeOrder code46; indexedPredecessors code46.graph) = adj46 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code46 vertices46 increasingRaw46,
    beq_iff_eq.mp edgesRaw46]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw46)

private theorem strict46 :
    4 * codeD code46 < (Fintype.card code46.Vertex - 6) * codeC code46 :=
  MostafaFinal.strict_of_compact code46 adj46 witness46 scaled46 2
    adjChecked46.symm bfsRaw46 scoresRaw46 marginRaw46

private theorem decoded46 : decodeKey 6 [32, 305, 560, 576, 848, 1105, 1106] = some code46 := by
  have hserial : serialCode code46 = [32, 305, 560, 576, 848, 1105, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code46 (by decide) (by decide +kernel)

private def code47 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 1, 0, 2].get⟩
private def adj47 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 7], [2, 6, 8], [5, 7, 9], [4, 6], [5, 9], [6, 8]]
private def witness47 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (5, 1), (3, 2), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled47 : Vector Nat 10 := #v[0, 0, 28, 16, 32, 20, 15, 12, 3, 2]
private def vertices47 : Vector code47.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code47.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code47.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code47.extra 6))⟩]
private def edges47 : List (code47.Vertex × code47.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code47.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code47.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code47.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code47.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code47.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code47.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw47 : bfsCheck 10 (adjData adj47) (witnessData witness47) = true :=
  Eq.refl true
private theorem scoresRaw47 : scoresCheck 10 2 (witnessData witness47) scaled47.toList = true :=
  Eq.refl true
private theorem marginRaw47 : marginCheck 10 (adjData adj47) scaled47.toList = true :=
  Eq.refl true
private theorem increasingRaw47 : increasing (vertices47.toList.map (vertexKey code47)) = true :=
  Eq.refl true
private theorem edgesRaw47 : ((orderedEdges code47) == edges47) = true :=
  Eq.refl true
private theorem adjRaw47 :
    ((predecessorsFrom code47 vertices47 edges47).toList == adj47.toList) = true :=
  Eq.refl true

private theorem adjChecked47 :
    (letI := codeOrder code47; indexedPredecessors code47.graph) = adj47 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code47 vertices47 increasingRaw47,
    beq_iff_eq.mp edgesRaw47]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw47)

private theorem strict47 :
    4 * codeD code47 < (Fintype.card code47.Vertex - 6) * codeC code47 :=
  MostafaFinal.strict_of_compact code47 adj47 witness47 scaled47 2
    adjChecked47.symm bfsRaw47 scoresRaw47 marginRaw47

private theorem decoded47 : decodeKey 6 [32, 305, 560, 576, 849, 1104, 1106] = some code47 := by
  have hserial : serialCode code47 = [32, 305, 560, 576, 849, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code47 (by decide) (by decide +kernel)

private def code48 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 1, 1, 1].get⟩
private def adj48 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 7], [2, 8, 9], [7, 8, 9], [4, 6], [5, 6], [5, 6]]
private def witness48 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 3), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (5, 2), (5, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 3), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2), (3, 3), (1, 1), (1, 1)], #v[(4, 3), (4, 1), (3, 3), (3, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled48 : Vector Nat 10 := #v[0, 0, 86, 48, 102, 53, 37, 40, 9, 9]
private def vertices48 : Vector code48.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code48.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code48.extra 6))⟩]
private def edges48 : List (code48.Vertex × code48.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code48.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code48.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code48.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code48.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw48 : bfsCheck 10 (adjData adj48) (witnessData witness48) = true :=
  Eq.refl true
private theorem scoresRaw48 : scoresCheck 10 6 (witnessData witness48) scaled48.toList = true :=
  Eq.refl true
private theorem marginRaw48 : marginCheck 10 (adjData adj48) scaled48.toList = true :=
  Eq.refl true
private theorem increasingRaw48 : increasing (vertices48.toList.map (vertexKey code48)) = true :=
  Eq.refl true
private theorem edgesRaw48 : ((orderedEdges code48) == edges48) = true :=
  Eq.refl true
private theorem adjRaw48 :
    ((predecessorsFrom code48 vertices48 edges48).toList == adj48.toList) = true :=
  Eq.refl true

private theorem adjChecked48 :
    (letI := codeOrder code48; indexedPredecessors code48.graph) = adj48 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code48 vertices48 increasingRaw48,
    beq_iff_eq.mp edgesRaw48]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw48)

private theorem strict48 :
    4 * codeD code48 < (Fintype.card code48.Vertex - 6) * codeC code48 :=
  MostafaFinal.strict_of_compact code48 adj48 witness48 scaled48 6
    adjChecked48.symm bfsRaw48 scoresRaw48 marginRaw48

private theorem decoded48 : decodeKey 6 [32, 305, 560, 576, 849, 1105, 1105] = some code48 := by
  have hserial : serialCode code48 = [32, 305, 560, 576, 849, 1105, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code48 (by decide) (by decide +kernel)

private def code49 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 1, 0, 0, 2].get⟩
private def adj49 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 7], [1, 4], [2, 3, 6], [6, 7, 8], [4, 5, 9], [2, 5], [5, 9], [6, 8]]
private def witness49 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2)], #v[(4, 1), (5, 2), (3, 1), (4, 2), (3, 2), (1, 1), (2, 2), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (3, 2), (1, 1), (0, 1)]]
private def scaled49 : Vector Nat 10 := #v[0, 0, 22, 16, 36, 14, 24, 8, 2, 4]
private def vertices49 : Vector code49.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code49.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code49.extra 6))⟩]
private def edges49 : List (code49.Vertex × code49.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code49.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code49.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code49.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code49.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw49 : bfsCheck 10 (adjData adj49) (witnessData witness49) = true :=
  Eq.refl true
private theorem scoresRaw49 : scoresCheck 10 2 (witnessData witness49) scaled49.toList = true :=
  Eq.refl true
private theorem marginRaw49 : marginCheck 10 (adjData adj49) scaled49.toList = true :=
  Eq.refl true
private theorem increasingRaw49 : increasing (vertices49.toList.map (vertexKey code49)) = true :=
  Eq.refl true
private theorem edgesRaw49 : ((orderedEdges code49) == edges49) = true :=
  Eq.refl true
private theorem adjRaw49 :
    ((predecessorsFrom code49 vertices49 edges49).toList == adj49.toList) = true :=
  Eq.refl true

private theorem adjChecked49 :
    (letI := codeOrder code49; indexedPredecessors code49.graph) = adj49 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code49 vertices49 increasingRaw49,
    beq_iff_eq.mp edgesRaw49]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw49)

private theorem strict49 :
    4 * codeD code49 < (Fintype.card code49.Vertex - 6) * codeC code49 :=
  MostafaFinal.strict_of_compact code49 adj49 witness49 scaled49 2
    adjChecked49.symm bfsRaw49 scoresRaw49 marginRaw49

private theorem decoded49 : decodeKey 6 [32, 305, 560, 577, 848, 1104, 1106] = some code49 := by
  have hserial : serialCode code49 = [32, 305, 560, 577, 848, 1104, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code49 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 305, 560, 576, 848, 1104, 1107],
  [32, 305, 560, 576, 848, 1105, 1106],
  [32, 305, 560, 576, 849, 1104, 1106],
  [32, 305, 560, 576, 849, 1105, 1105],
  [32, 305, 560, 577, 848, 1104, 1106]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code45, code46, code47, code48, code49] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded45, decoded46, decoded47, decoded48, decoded49]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict45
  · exact strict46
  · exact strict47
  · exact strict48
  · exact strict49

end ScoreK6From0045To0050
