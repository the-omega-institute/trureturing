/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0115To0120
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

namespace ScoreK6From0115To0120

private def code115 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 1, 0, 0, 0, 1, 1].get⟩
private def adj115 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 7], [2, 5], [4, 6, 8], [3, 5, 9], [3, 8, 9], [5, 7], [6, 7]]
private def witness115 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 2), (3, 2), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1)]]
private def scaled115 : Vector Nat 10 := #v[0, 16, 0, 29, 16, 30, 27, 11, 6, 1]
private def vertices115 : Vector code115.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code115.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code115.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code115.extra 6))⟩]
private def edges115 : List (code115.Vertex × code115.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code115.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code115.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code115.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code115.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code115.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code115.extra 6))⟩, Sum.inl 5)]

private theorem bfsRaw115 : bfsCheck 10 (adjData adj115) (witnessData witness115) = true :=
  Eq.refl true
private theorem scoresRaw115 : scoresCheck 10 2 (witnessData witness115) scaled115.toList = true :=
  Eq.refl true
private theorem marginRaw115 : marginCheck 10 (adjData adj115) scaled115.toList = true :=
  Eq.refl true
private theorem increasingRaw115 : increasing (vertices115.toList.map (vertexKey code115)) = true :=
  Eq.refl true
private theorem edgesRaw115 : ((orderedEdges code115) == edges115) = true :=
  Eq.refl true
private theorem adjRaw115 :
    ((predecessorsFrom code115 vertices115 edges115).toList == adj115.toList) = true :=
  Eq.refl true

private theorem adjChecked115 :
    (letI := codeOrder code115; indexedPredecessors code115.graph) = adj115 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code115 vertices115 increasingRaw115,
    beq_iff_eq.mp edgesRaw115]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw115)

private theorem strict115 :
    4 * codeD code115 < (Fintype.card code115.Vertex - 6) * codeC code115 :=
  MostafaFinal.strict_of_compact code115 adj115 witness115 scaled115 2
    adjChecked115.symm bfsRaw115 scoresRaw115 marginRaw115

private theorem decoded115 : decodeKey 6 [33, 305, 576, 592, 832, 849, 1105] = some code115 := by
  have hserial : serialCode code115 = [33, 305, 576, 592, 832, 849, 1105] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code115 (by decide) (by decide +kernel)

private def code116 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 1, 0, 0, 0, 2, 0].get⟩
private def adj116 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 7], [2, 5], [4, 6, 8], [3, 5, 7], [3, 6, 9], [5, 9], [7, 8]]
private def witness116 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1)]]
private def scaled116 : Vector Nat 10 := #v[0, 16, 0, 28, 16, 33, 27, 11, 6, 5]
private def vertices116 : Vector code116.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code116.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code116.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩]
private def edges116 : List (code116.Vertex × code116.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code116.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code116.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code116.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code116.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw116 : bfsCheck 10 (adjData adj116) (witnessData witness116) = true :=
  Eq.refl true
private theorem scoresRaw116 : scoresCheck 10 2 (witnessData witness116) scaled116.toList = true :=
  Eq.refl true
private theorem marginRaw116 : marginCheck 10 (adjData adj116) scaled116.toList = true :=
  Eq.refl true
private theorem increasingRaw116 : increasing (vertices116.toList.map (vertexKey code116)) = true :=
  Eq.refl true
private theorem edgesRaw116 : ((orderedEdges code116) == edges116) = true :=
  Eq.refl true
private theorem adjRaw116 :
    ((predecessorsFrom code116 vertices116 edges116).toList == adj116.toList) = true :=
  Eq.refl true

private theorem adjChecked116 :
    (letI := codeOrder code116; indexedPredecessors code116.graph) = adj116 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code116 vertices116 increasingRaw116,
    beq_iff_eq.mp edgesRaw116]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw116)

private theorem strict116 :
    4 * codeD code116 < (Fintype.card code116.Vertex - 6) * codeC code116 :=
  MostafaFinal.strict_of_compact code116 adj116 witness116 scaled116 2
    adjChecked116.symm bfsRaw116 scoresRaw116 marginRaw116

private theorem decoded116 : decodeKey 6 [33, 305, 576, 592, 832, 850, 1104] = some code116 := by
  have hserial : serialCode code116 = [33, 305, 576, 592, 832, 850, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code116 (by decide) (by decide +kernel)

private def code117 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 1, 0, 0, 1, 1, 0].get⟩
private def adj117 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 7], [2, 5], [4, 8, 9], [3, 7, 8], [3, 6, 9], [5, 6], [5, 7]]
private def witness117 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (7, 2), (2, 1), (6, 2), (5, 2), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (0, 1), (5, 2), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]
private def scaled117 : Vector Nat 10 := #v[0, 16, 0, 28, 16, 30, 17, 17, 15, 15]
private def vertices117 : Vector code117.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code117.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code117.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩]
private def edges117 : List (code117.Vertex × code117.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code117.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code117.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code117.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code117.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw117 : bfsCheck 10 (adjData adj117) (witnessData witness117) = true :=
  Eq.refl true
private theorem scoresRaw117 : scoresCheck 10 2 (witnessData witness117) scaled117.toList = true :=
  Eq.refl true
private theorem marginRaw117 : marginCheck 10 (adjData adj117) scaled117.toList = true :=
  Eq.refl true
private theorem increasingRaw117 : increasing (vertices117.toList.map (vertexKey code117)) = true :=
  Eq.refl true
private theorem edgesRaw117 : ((orderedEdges code117) == edges117) = true :=
  Eq.refl true
private theorem adjRaw117 :
    ((predecessorsFrom code117 vertices117 edges117).toList == adj117.toList) = true :=
  Eq.refl true

private theorem adjChecked117 :
    (letI := codeOrder code117; indexedPredecessors code117.graph) = adj117 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code117 vertices117 increasingRaw117,
    beq_iff_eq.mp edgesRaw117]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw117)

private theorem strict117 :
    4 * codeD code117 < (Fintype.card code117.Vertex - 6) * codeC code117 :=
  MostafaFinal.strict_of_compact code117 adj117 witness117 scaled117 2
    adjChecked117.symm bfsRaw117 scoresRaw117 marginRaw117

private theorem decoded117 : decodeKey 6 [33, 305, 576, 592, 833, 849, 1104] = some code117 := by
  have hserial : serialCode code117 = [33, 305, 576, 592, 833, 849, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code117 (by decide) (by decide +kernel)

private def code118 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 1, 0, 1, 0, 1, 0].get⟩
private def adj118 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 8], [2, 5], [4, 6, 9], [3, 5, 7], [6, 8, 9], [3, 7], [5, 7]]
private def witness118 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (5, 3)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (4, 3)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 3), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 3), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (3, 3), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (2, 2)], #v[(4, 2), (3, 2), (4, 2), (2, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (5, 3), (1, 1), (4, 3), (3, 3), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(5, 3), (4, 3), (3, 1), (3, 3), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (0, 1)]]
private def scaled118 : Vector Nat 10 := #v[0, 48, 0, 93, 48, 93, 96, 36, 15, 15]
private def vertices118 : Vector code118.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code118.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code118.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩]
private def edges118 : List (code118.Vertex × code118.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code118.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code118.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code118.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code118.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw118 : bfsCheck 10 (adjData adj118) (witnessData witness118) = true :=
  Eq.refl true
private theorem scoresRaw118 : scoresCheck 10 6 (witnessData witness118) scaled118.toList = true :=
  Eq.refl true
private theorem marginRaw118 : marginCheck 10 (adjData adj118) scaled118.toList = true :=
  Eq.refl true
private theorem increasingRaw118 : increasing (vertices118.toList.map (vertexKey code118)) = true :=
  Eq.refl true
private theorem edgesRaw118 : ((orderedEdges code118) == edges118) = true :=
  Eq.refl true
private theorem adjRaw118 :
    ((predecessorsFrom code118 vertices118 edges118).toList == adj118.toList) = true :=
  Eq.refl true

private theorem adjChecked118 :
    (letI := codeOrder code118; indexedPredecessors code118.graph) = adj118 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code118 vertices118 increasingRaw118,
    beq_iff_eq.mp edgesRaw118]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw118)

private theorem strict118 :
    4 * codeD code118 < (Fintype.card code118.Vertex - 6) * codeC code118 :=
  MostafaFinal.strict_of_compact code118 adj118 witness118 scaled118 6
    adjChecked118.symm bfsRaw118 scoresRaw118 marginRaw118

private theorem decoded118 : decodeKey 6 [33, 305, 576, 593, 832, 849, 1104] = some code118 := by
  have hserial : serialCode code118 = [33, 305, 576, 593, 832, 849, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code118 (by decide) (by decide +kernel)

private def code119 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 1, 0, 1, 1, 0, 0].get⟩
private def adj119 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 8], [2, 5], [4, 7, 9], [3, 7, 9], [5, 6, 8], [3, 7], [5, 6]]
private def witness119 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (7, 3), (2, 1), (6, 3), (5, 3), (3, 1), (4, 2), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (6, 3), (1, 1), (5, 3), (4, 3), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(7, 3), (6, 3), (0, 1), (5, 3), (1, 1), (2, 1), (4, 2), (3, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 3), (0, 1), (4, 3), (3, 3), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(6, 3), (5, 3), (1, 1), (4, 3), (0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(5, 3), (4, 3), (2, 1), (3, 3), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 2), (3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 3)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 3), (0, 1)]]
private def scaled119 : Vector Nat 10 := #v[0, 48, 0, 89, 48, 89, 70, 70, 27, 27]
private def vertices119 : Vector code119.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code119.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩]
private def edges119 : List (code119.Vertex × code119.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code119.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code119.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private theorem bfsRaw119 : bfsCheck 10 (adjData adj119) (witnessData witness119) = true :=
  Eq.refl true
private theorem scoresRaw119 : scoresCheck 10 6 (witnessData witness119) scaled119.toList = true :=
  Eq.refl true
private theorem marginRaw119 : marginCheck 10 (adjData adj119) scaled119.toList = true :=
  Eq.refl true
private theorem increasingRaw119 : increasing (vertices119.toList.map (vertexKey code119)) = true :=
  Eq.refl true
private theorem edgesRaw119 : ((orderedEdges code119) == edges119) = true :=
  Eq.refl true
private theorem adjRaw119 :
    ((predecessorsFrom code119 vertices119 edges119).toList == adj119.toList) = true :=
  Eq.refl true

private theorem adjChecked119 :
    (letI := codeOrder code119; indexedPredecessors code119.graph) = adj119 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code119 vertices119 increasingRaw119,
    beq_iff_eq.mp edgesRaw119]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw119)

private theorem strict119 :
    4 * codeD code119 < (Fintype.card code119.Vertex - 6) * codeC code119 :=
  MostafaFinal.strict_of_compact code119 adj119 witness119 scaled119 6
    adjChecked119.symm bfsRaw119 scoresRaw119 marginRaw119

private theorem decoded119 : decodeKey 6 [33, 305, 576, 593, 833, 848, 1104] = some code119 := by
  have hserial : serialCode code119 = [33, 305, 576, 593, 833, 848, 1104] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code119 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [33, 305, 576, 592, 832, 849, 1105],
  [33, 305, 576, 592, 832, 850, 1104],
  [33, 305, 576, 592, 833, 849, 1104],
  [33, 305, 576, 593, 832, 849, 1104],
  [33, 305, 576, 593, 833, 848, 1104]
]

theorem all_strict : MostafaFinal.ScoresOn 6 keys := by
  have decoded : keys.filterMap (decodeKey 6) = [code115, code116, code117, code118, code119] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded115, decoded116, decoded117, decoded118, decoded119]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict115
  · exact strict116
  · exact strict117
  · exact strict118
  · exact strict119

end ScoreK6From0115To0120
