/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0070To0075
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

namespace ScoreK6From0070To0075

private def code70 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 0, 2, 1].get⟩
private def adj70 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 4, 7], [2, 3, 9], [6, 8, 9], [2, 5], [3, 8], [5, 7], [4, 5]]
private def witness70 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (1, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 2)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled70 : Vector Nat 10 := #v[0, 0, 22, 24, 27, 14, 8, 7, 7, 5]
private def vertices70 : Vector code70.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code70.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code70.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code70.extra 6))⟩]
private def edges70 : List (code70.Vertex × code70.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code70.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code70.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code70.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code70.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code70.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code70.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw70 : bfsCheck 10 (adjData adj70) (witnessData witness70) = true :=
  Eq.refl true
private theorem scoresRaw70 : scoresCheck 10 2 (witnessData witness70) scaled70.toList = true :=
  Eq.refl true
private theorem marginRaw70 : marginCheck 10 (adjData adj70) scaled70.toList = true :=
  Eq.refl true
private theorem increasingRaw70 : increasing (vertices70.toList.map (vertexKey code70)) = true :=
  Eq.refl true
private theorem edgesRaw70 : ((orderedEdges code70) == edges70) = true :=
  Eq.refl true
private theorem adjRaw70 :
    ((predecessorsFrom code70 vertices70 edges70).toList == adj70.toList) = true :=
  Eq.refl true

private theorem adjChecked70 :
    (letI := codeOrder code70; indexedPredecessors code70.graph) = adj70 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code70 vertices70 increasingRaw70,
    beq_iff_eq.mp edgesRaw70]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw70)

private theorem strict70 :
    4 * codeD code70 < (Fintype.card code70.Vertex - 6) * codeC code70 :=
  MostafaFinal.strict_of_compact code70 adj70 witness70 scaled70 2
    adjChecked70.symm bfsRaw70 scoresRaw70 marginRaw70

private theorem decoded70 : decodeKey 6 [32, 304, 576, 593, 832, 850, 1105] = some code70 := by
  have hserial : serialCode code70 = [32, 304, 576, 593, 832, 850, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code70 (by decide) (by decide +kernel)

private def code71 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 0, 3, 0].get⟩
private def adj71 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 4, 7], [2, 3, 5], [4, 6, 9], [2, 5], [3, 8], [7, 9], [5, 8]]
private def witness71 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 3), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(5, 3), (3, 1), (4, 3), (2, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 2), (3, 2), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled71 : Vector Nat 10 := #v[0, 0, 59, 80, 93, 60, 16, 25, 17, 28]
private def vertices71 : Vector code71.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code71.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code71.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code71.extra 5))⟩]
private def edges71 : List (code71.Vertex × code71.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code71.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code71.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code71.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code71.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code71.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code71.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw71 : bfsCheck 10 (adjData adj71) (witnessData witness71) = true :=
  Eq.refl true
private theorem scoresRaw71 : scoresCheck 10 6 (witnessData witness71) scaled71.toList = true :=
  Eq.refl true
private theorem marginRaw71 : marginCheck 10 (adjData adj71) scaled71.toList = true :=
  Eq.refl true
private theorem increasingRaw71 : increasing (vertices71.toList.map (vertexKey code71)) = true :=
  Eq.refl true
private theorem edgesRaw71 : ((orderedEdges code71) == edges71) = true :=
  Eq.refl true
private theorem adjRaw71 :
    ((predecessorsFrom code71 vertices71 edges71).toList == adj71.toList) = true :=
  Eq.refl true

private theorem adjChecked71 :
    (letI := codeOrder code71; indexedPredecessors code71.graph) = adj71 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code71 vertices71 increasingRaw71,
    beq_iff_eq.mp edgesRaw71]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw71)

private theorem strict71 :
    4 * codeD code71 < (Fintype.card code71.Vertex - 6) * codeC code71 :=
  MostafaFinal.strict_of_compact code71 adj71 witness71 scaled71 6
    adjChecked71.symm bfsRaw71 scoresRaw71 marginRaw71

private theorem decoded71 : decodeKey 6 [32, 304, 576, 593, 832, 851, 1104] = some code71 := by
  have hserial : serialCode code71 = [32, 304, 576, 593, 832, 851, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code71 (by decide) (by decide +kernel)

private def code72 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 1, 0, 2].get⟩
private def adj72 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 7], [2, 7, 8], [3, 6, 9], [2, 5], [3, 4], [4, 9], [5, 8]]
private def witness72 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 3), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 2)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1)]]
private def scaled72 : Vector Nat 10 := #v[0, 0, 62, 62, 63, 63, 32, 32, 17, 17]
private def vertices72 : Vector code72.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code72.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code72.extra 6))⟩]
private def edges72 : List (code72.Vertex × code72.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code72.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code72.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code72.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code72.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw72 : bfsCheck 10 (adjData adj72) (witnessData witness72) = true :=
  Eq.refl true
private theorem scoresRaw72 : scoresCheck 10 6 (witnessData witness72) scaled72.toList = true :=
  Eq.refl true
private theorem marginRaw72 : marginCheck 10 (adjData adj72) scaled72.toList = true :=
  Eq.refl true
private theorem increasingRaw72 : increasing (vertices72.toList.map (vertexKey code72)) = true :=
  Eq.refl true
private theorem edgesRaw72 : ((orderedEdges code72) == edges72) = true :=
  Eq.refl true
private theorem adjRaw72 :
    ((predecessorsFrom code72 vertices72 edges72).toList == adj72.toList) = true :=
  Eq.refl true

private theorem adjChecked72 :
    (letI := codeOrder code72; indexedPredecessors code72.graph) = adj72 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code72 vertices72 increasingRaw72,
    beq_iff_eq.mp edgesRaw72]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw72)

private theorem strict72 :
    4 * codeD code72 < (Fintype.card code72.Vertex - 6) * codeC code72 :=
  MostafaFinal.strict_of_compact code72 adj72 witness72 scaled72 6
    adjChecked72.symm bfsRaw72 scoresRaw72 marginRaw72

private theorem decoded72 : decodeKey 6 [32, 304, 576, 593, 833, 848, 1106] = some code72 := by
  have hserial : serialCode code72 = [32, 304, 576, 593, 833, 848, 1106] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code72 (by decide) (by decide +kernel)

private def code73 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 1, 1, 1].get⟩
private def adj73 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 7, 8], [2, 7, 9], [6, 8, 9], [2, 5], [3, 4], [3, 5], [4, 5]]
private def witness73 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1)]]
private def scaled73 : Vector Nat 10 := #v[0, 0, 20, 20, 23, 17, 8, 15, 11, 4]
private def vertices73 : Vector code73.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code73.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code73.extra 6))⟩]
private def edges73 : List (code73.Vertex × code73.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code73.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code73.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code73.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code73.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw73 : bfsCheck 10 (adjData adj73) (witnessData witness73) = true :=
  Eq.refl true
private theorem scoresRaw73 : scoresCheck 10 2 (witnessData witness73) scaled73.toList = true :=
  Eq.refl true
private theorem marginRaw73 : marginCheck 10 (adjData adj73) scaled73.toList = true :=
  Eq.refl true
private theorem increasingRaw73 : increasing (vertices73.toList.map (vertexKey code73)) = true :=
  Eq.refl true
private theorem edgesRaw73 : ((orderedEdges code73) == edges73) = true :=
  Eq.refl true
private theorem adjRaw73 :
    ((predecessorsFrom code73 vertices73 edges73).toList == adj73.toList) = true :=
  Eq.refl true

private theorem adjChecked73 :
    (letI := codeOrder code73; indexedPredecessors code73.graph) = adj73 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code73 vertices73 increasingRaw73,
    beq_iff_eq.mp edgesRaw73]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw73)

private theorem strict73 :
    4 * codeD code73 < (Fintype.card code73.Vertex - 6) * codeC code73 :=
  MostafaFinal.strict_of_compact code73 adj73 witness73 scaled73 2
    adjChecked73.symm bfsRaw73 scoresRaw73 marginRaw73

private theorem decoded73 : decodeKey 6 [32, 304, 576, 593, 833, 849, 1105] = some code73 := by
  have hserial : serialCode code73 = [32, 304, 576, 593, 833, 849, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code73 (by decide) (by decide +kernel)

private def code74 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 1, 2, 0].get⟩
private def adj74 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 7, 8], [2, 5, 7], [4, 6, 9], [2, 5], [3, 4], [3, 9], [5, 8]]
private def witness74 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1), (5, 3), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (4, 2), (5, 3), (2, 1), (2, 1), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1), (4, 3), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (4, 3), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (2, 1)], #v[(3, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 3), (1, 1), (4, 3), (2, 2), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 2)], #v[(5, 3), (2, 1), (4, 3), (1, 1), (3, 2), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1)]]
private def scaled74 : Vector Nat 10 := #v[0, 0, 58, 64, 85, 58, 16, 57, 25, 33]
private def vertices74 : Vector code74.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code74.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code74.extra 5))⟩]
private def edges74 : List (code74.Vertex × code74.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code74.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code74.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code74.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code74.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw74 : bfsCheck 10 (adjData adj74) (witnessData witness74) = true :=
  Eq.refl true
private theorem scoresRaw74 : scoresCheck 10 6 (witnessData witness74) scaled74.toList = true :=
  Eq.refl true
private theorem marginRaw74 : marginCheck 10 (adjData adj74) scaled74.toList = true :=
  Eq.refl true
private theorem increasingRaw74 : increasing (vertices74.toList.map (vertexKey code74)) = true :=
  Eq.refl true
private theorem edgesRaw74 : ((orderedEdges code74) == edges74) = true :=
  Eq.refl true
private theorem adjRaw74 :
    ((predecessorsFrom code74 vertices74 edges74).toList == adj74.toList) = true :=
  Eq.refl true

private theorem adjChecked74 :
    (letI := codeOrder code74; indexedPredecessors code74.graph) = adj74 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code74 vertices74 increasingRaw74,
    beq_iff_eq.mp edgesRaw74]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw74)

private theorem strict74 :
    4 * codeD code74 < (Fintype.card code74.Vertex - 6) * codeC code74 :=
  MostafaFinal.strict_of_compact code74 adj74 witness74 scaled74 6
    adjChecked74.symm bfsRaw74 scoresRaw74 marginRaw74

private theorem decoded74 : decodeKey 6 [32, 304, 576, 593, 833, 850, 1104] = some code74 := by
  have hserial : serialCode code74 = [32, 304, 576, 593, 833, 850, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code74 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [32, 304, 576, 593, 832, 850, 1105],
  [32, 304, 576, 593, 832, 851, 1104],
  [32, 304, 576, 593, 833, 848, 1106],
  [32, 304, 576, 593, 833, 849, 1105],
  [32, 304, 576, 593, 833, 850, 1104]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code70, code71, code72, code73, code74] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded70, decoded71, decoded72, decoded73, decoded74]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict70
  · exact strict71
  · exact strict72
  · exact strict73
  · exact strict74

end ScoreK6From0070To0075
