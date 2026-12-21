/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0115To0120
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

namespace ScoreK4From0115To0120

private def code115 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 2, 3].get⟩
private def adj115 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 7, 8], [9, 10, 12], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [3, 8], [3, 11], [10, 12], [3, 11]]
private def witness115 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 2), (3, 2), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (8, 4), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled115 : Vector Nat 13 := #v[0, 88, 158, 110, 26, 10, 20, 46, 140, 128, 20, 2, 20]
private def vertices115 : Vector code115.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code115.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code115.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code115.extra 4))⟩]
private def edges115 : List (code115.Vertex × code115.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code115.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code115.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code115.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code115.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code115.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code115.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code115.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code115.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code115.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code115.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw115 : bfsCheck 13 (adjData adj115) (witnessData witness115) = true :=
  Eq.refl true
private theorem scoresRaw115 : scoresCheck 13 4 (witnessData witness115) scaled115.toList = true :=
  Eq.refl true
private theorem marginRaw115 : marginCheck 13 (adjData adj115) scaled115.toList = true :=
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
  MostafaFinal.strict_of_compact code115 adj115 witness115 scaled115 4
    adjChecked115.symm bfsRaw115 scoresRaw115 marginRaw115

private theorem decoded115 : decodeKey 4 [16, 288, 292, 562, 819] = some code115 := by
  have hserial : serialCode code115 = [16, 288, 292, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code115 (by decide) (by decide +kernel)

private def code116 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 0, 4].get⟩
private def adj116 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 9, 12], [1, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [3, 11]]
private def witness116 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled116 : Vector Nat 13 := #v[0, 24, 40, 33, 10, 4, 3, 8, 14, 9, 1, 1, 9]
private def vertices116 : Vector code116.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code116.extra 4))⟩]
private def edges116 : List (code116.Vertex × code116.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code116.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code116.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code116.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code116.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code116.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code116.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code116.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code116.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw116 : bfsCheck 13 (adjData adj116) (witnessData witness116) = true :=
  Eq.refl true
private theorem scoresRaw116 : scoresCheck 13 1 (witnessData witness116) scaled116.toList = true :=
  Eq.refl true
private theorem marginRaw116 : marginCheck 13 (adjData adj116) scaled116.toList = true :=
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
  MostafaFinal.strict_of_compact code116 adj116 witness116 scaled116 1
    adjChecked116.symm bfsRaw116 scoresRaw116 marginRaw116

private theorem decoded116 : decodeKey 4 [16, 288, 293, 560, 820] = some code116 := by
  have hserial : serialCode code116 = [16, 288, 293, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code116 (by decide) (by decide +kernel)

private def code117 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 1, 3].get⟩
private def adj117 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 8, 9], [8, 10, 12], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [2, 7], [3, 11], [10, 12], [3, 11]]
private def witness117 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 2), (7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled117 : Vector Nat 13 := #v[0, 48, 80, 55, 20, 8, 6, 16, 64, 28, 10, 1, 10]
private def vertices117 : Vector code117.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code117.extra 4))⟩]
private def edges117 : List (code117.Vertex × code117.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code117.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code117.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code117.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code117.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code117.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code117.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code117.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw117 : bfsCheck 13 (adjData adj117) (witnessData witness117) = true :=
  Eq.refl true
private theorem scoresRaw117 : scoresCheck 13 2 (witnessData witness117) scaled117.toList = true :=
  Eq.refl true
private theorem marginRaw117 : marginCheck 13 (adjData adj117) scaled117.toList = true :=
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

private theorem decoded117 : decodeKey 4 [16, 288, 293, 561, 819] = some code117 := by
  have hserial : serialCode code117 = [16, 288, 293, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code117 (by decide) (by decide +kernel)

private def code118 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 6, 0, 3].get⟩
private def adj118 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 12], [2, 9, 11], [1, 5], [4, 6], [5, 7], [6, 8], [7, 12], [3, 10], [9, 11], [3, 10], [2, 8]]
private def witness118 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 2)], #v[(4, 1), (3, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 4), (6, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]
private def scaled118 : Vector Nat 13 := #v[0, 102, 156, 110, 52, 32, 20, 26, 44, 20, 2, 20, 64]
private def vertices118 : Vector code118.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code118.extra 2))⟩]
private def edges118 : List (code118.Vertex × code118.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code118.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code118.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw118 : bfsCheck 13 (adjData adj118) (witnessData witness118) = true :=
  Eq.refl true
private theorem scoresRaw118 : scoresCheck 13 4 (witnessData witness118) scaled118.toList = true :=
  Eq.refl true
private theorem marginRaw118 : marginCheck 13 (adjData adj118) scaled118.toList = true :=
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
  MostafaFinal.strict_of_compact code118 adj118 witness118 scaled118 4
    adjChecked118.symm bfsRaw118 scoresRaw118 marginRaw118

private theorem decoded118 : decodeKey 4 [16, 288, 294, 560, 819] = some code118 := by
  have hserial : serialCode code118 = [16, 288, 294, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code118 (by decide) (by decide +kernel)

private def code119 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 0, 7].get⟩
private def adj119 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 5], [1, 2], [2, 6, 12], [1, 2], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness119 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 4), (7, 4), (5, 2), (6, 2), (4, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled119 : Vector Nat 13 := #v[0, 46, 130, 36, 158, 36, 68, 48, 28, 18, 28, 48, 68]
private def vertices119 : Vector code119.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code119.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code119.extra 4))⟩]
private def edges119 : List (code119.Vertex × code119.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code119.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code119.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw119 : bfsCheck 13 (adjData adj119) (witnessData witness119) = true :=
  Eq.refl true
private theorem scoresRaw119 : scoresCheck 13 4 (witnessData witness119) scaled119.toList = true :=
  Eq.refl true
private theorem marginRaw119 : marginCheck 13 (adjData adj119) scaled119.toList = true :=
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
  MostafaFinal.strict_of_compact code119 adj119 witness119 scaled119 4
    adjChecked119.symm bfsRaw119 scoresRaw119 marginRaw119

private theorem decoded119 : decodeKey 4 [16, 289, 289, 560, 823] = some code119 := by
  have hserial : serialCode code119 = [16, 289, 289, 560, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code119 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 292, 562, 819],
  [16, 288, 293, 560, 820],
  [16, 288, 293, 561, 819],
  [16, 288, 294, 560, 819],
  [16, 289, 289, 560, 823]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code115, code116, code117, code118, code119] := by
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

end ScoreK4From0115To0120
