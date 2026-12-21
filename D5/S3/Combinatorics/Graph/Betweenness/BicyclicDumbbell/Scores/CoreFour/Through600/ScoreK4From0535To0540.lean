/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0535To0540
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

namespace ScoreK4From0535To0540

private def code535 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 3].get⟩
private def adj535 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 9], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [3, 8]]
private def witness535 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (4, 2), (2, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled535 : Vector Nat 10 := #v[0, 96, 74, 74, 14, 2, 14, 14, 2, 14]
private def vertices535 : Vector code535.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code535.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code535.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code535.extra 4))⟩]
private def edges535 : List (code535.Vertex × code535.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code535.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code535.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code535.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code535.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code535.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code535.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code535.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code535.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code535.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw535 : bfsCheck 10 (adjData adj535) (witnessData witness535) = true :=
  Eq.refl true
private theorem scoresRaw535 : scoresCheck 10 4 (witnessData witness535) scaled535.toList = true :=
  Eq.refl true
private theorem marginRaw535 : marginCheck 10 (adjData adj535) scaled535.toList = true :=
  Eq.refl true
private theorem increasingRaw535 : increasing (vertices535.toList.map (vertexKey code535)) = true :=
  Eq.refl true
private theorem edgesRaw535 : ((orderedEdges code535) == edges535) = true :=
  Eq.refl true
private theorem adjRaw535 :
    ((predecessorsFrom code535 vertices535 edges535).toList == adj535.toList) = true :=
  Eq.refl true

private theorem adjChecked535 :
    (letI := codeOrder code535; indexedPredecessors code535.graph) = adj535 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code535 vertices535 increasingRaw535,
    beq_iff_eq.mp edgesRaw535]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw535)

private theorem strict535 :
    4 * codeD code535 < (Fintype.card code535.Vertex - 6) * codeC code535 :=
  MostafaFinal.strict_of_compact code535 adj535 witness535 scaled535 4
    adjChecked535.symm bfsRaw535 scoresRaw535 marginRaw535

private theorem decoded535 : decodeKey 4 [16, 288, 304, 547, 819] = some code535 := by
  have hserial : serialCode code535 = [16, 288, 304, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code535 (by decide) (by decide +kernel)

private def code536 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 4].get⟩
private def adj536 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 10], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [3, 9]]
private def witness536 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled536 : Vector Nat 11 := #v[0, 58, 43, 50, 8, 1, 8, 14, 2, 2, 14]
private def vertices536 : Vector code536.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code536.extra 4))⟩]
private def edges536 : List (code536.Vertex × code536.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code536.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code536.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code536.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code536.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code536.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code536.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code536.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw536 : bfsCheck 11 (adjData adj536) (witnessData witness536) = true :=
  Eq.refl true
private theorem scoresRaw536 : scoresCheck 11 2 (witnessData witness536) scaled536.toList = true :=
  Eq.refl true
private theorem marginRaw536 : marginCheck 11 (adjData adj536) scaled536.toList = true :=
  Eq.refl true
private theorem increasingRaw536 : increasing (vertices536.toList.map (vertexKey code536)) = true :=
  Eq.refl true
private theorem edgesRaw536 : ((orderedEdges code536) == edges536) = true :=
  Eq.refl true
private theorem adjRaw536 :
    ((predecessorsFrom code536 vertices536 edges536).toList == adj536.toList) = true :=
  Eq.refl true

private theorem adjChecked536 :
    (letI := codeOrder code536; indexedPredecessors code536.graph) = adj536 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code536 vertices536 increasingRaw536,
    beq_iff_eq.mp edgesRaw536]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw536)

private theorem strict536 :
    4 * codeD code536 < (Fintype.card code536.Vertex - 6) * codeC code536 :=
  MostafaFinal.strict_of_compact code536 adj536 witness536 scaled536 2
    adjChecked536.symm bfsRaw536 scoresRaw536 marginRaw536

private theorem decoded536 : decodeKey 4 [16, 288, 304, 547, 820] = some code536 := by
  have hserial : serialCode code536 = [16, 288, 304, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code536 (by decide) (by decide +kernel)

private def code537 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 3, 3].get⟩
private def adj537 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 8, 10], [1, 3], [2, 6], [5, 7], [2, 6], [3, 9], [8, 10], [3, 9]]
private def witness537 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 4), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled537 : Vector Nat 11 := #v[0, 116, 86, 86, 96, 16, 2, 16, 16, 2, 16]
private def vertices537 : Vector code537.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code537.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code537.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code537.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code537.extra 4))⟩]
private def edges537 : List (code537.Vertex × code537.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code537.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code537.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code537.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code537.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code537.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code537.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code537.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code537.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code537.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code537.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code537.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw537 : bfsCheck 11 (adjData adj537) (witnessData witness537) = true :=
  Eq.refl true
private theorem scoresRaw537 : scoresCheck 11 4 (witnessData witness537) scaled537.toList = true :=
  Eq.refl true
private theorem marginRaw537 : marginCheck 11 (adjData adj537) scaled537.toList = true :=
  Eq.refl true
private theorem increasingRaw537 : increasing (vertices537.toList.map (vertexKey code537)) = true :=
  Eq.refl true
private theorem edgesRaw537 : ((orderedEdges code537) == edges537) = true :=
  Eq.refl true
private theorem adjRaw537 :
    ((predecessorsFrom code537 vertices537 edges537).toList == adj537.toList) = true :=
  Eq.refl true

private theorem adjChecked537 :
    (letI := codeOrder code537; indexedPredecessors code537.graph) = adj537 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code537 vertices537 increasingRaw537,
    beq_iff_eq.mp edgesRaw537]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw537)

private theorem strict537 :
    4 * codeD code537 < (Fintype.card code537.Vertex - 6) * codeC code537 :=
  MostafaFinal.strict_of_compact code537 adj537 witness537 scaled537 4
    adjChecked537.symm bfsRaw537 scoresRaw537 marginRaw537

private theorem decoded537 : decodeKey 4 [16, 288, 305, 547, 819] = some code537 := by
  have hserial : serialCode code537 = [16, 288, 305, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code537 (by decide) (by decide +kernel)

private def code538 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 3, 3].get⟩
private def adj538 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 8, 10], [3, 6], [5, 7], [3, 6], [4, 9], [8, 10], [4, 9]]
private def witness538 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (4, 2), (2, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled538 : Vector Nat 11 := #v[0, 36, 128, 86, 86, 16, 2, 16, 16, 2, 16]
private def vertices538 : Vector code538.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code538.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code538.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code538.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code538.extra 4))⟩]
private def edges538 : List (code538.Vertex × code538.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code538.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code538.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code538.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code538.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code538.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code538.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code538.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code538.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code538.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code538.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code538.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw538 : bfsCheck 11 (adjData adj538) (witnessData witness538) = true :=
  Eq.refl true
private theorem scoresRaw538 : scoresCheck 11 4 (witnessData witness538) scaled538.toList = true :=
  Eq.refl true
private theorem marginRaw538 : marginCheck 11 (adjData adj538) scaled538.toList = true :=
  Eq.refl true
private theorem increasingRaw538 : increasing (vertices538.toList.map (vertexKey code538)) = true :=
  Eq.refl true
private theorem edgesRaw538 : ((orderedEdges code538) == edges538) = true :=
  Eq.refl true
private theorem adjRaw538 :
    ((predecessorsFrom code538 vertices538 edges538).toList == adj538.toList) = true :=
  Eq.refl true

private theorem adjChecked538 :
    (letI := codeOrder code538; indexedPredecessors code538.graph) = adj538 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code538 vertices538 increasingRaw538,
    beq_iff_eq.mp edgesRaw538]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw538)

private theorem strict538 :
    4 * codeD code538 < (Fintype.card code538.Vertex - 6) * codeC code538 :=
  MostafaFinal.strict_of_compact code538 adj538 witness538 scaled538 4
    adjChecked538.symm bfsRaw538 scoresRaw538 marginRaw538

private theorem decoded538 : decodeKey 4 [17, 288, 304, 547, 819] = some code538 := by
  have hserial : serialCode code538 = [17, 288, 304, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code538 (by decide) (by decide +kernel)

private def code539 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 5].get⟩
private def adj539 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 11], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness539 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 4), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled539 : Vector Nat 12 := #v[0, 136, 98, 128, 18, 2, 18, 44, 20, 8, 20, 44]
private def vertices539 : Vector code539.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code539.extra 4))⟩]
private def edges539 : List (code539.Vertex × code539.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code539.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code539.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code539.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code539.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code539.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code539.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code539.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code539.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw539 : bfsCheck 12 (adjData adj539) (witnessData witness539) = true :=
  Eq.refl true
private theorem scoresRaw539 : scoresCheck 12 4 (witnessData witness539) scaled539.toList = true :=
  Eq.refl true
private theorem marginRaw539 : marginCheck 12 (adjData adj539) scaled539.toList = true :=
  Eq.refl true
private theorem increasingRaw539 : increasing (vertices539.toList.map (vertexKey code539)) = true :=
  Eq.refl true
private theorem edgesRaw539 : ((orderedEdges code539) == edges539) = true :=
  Eq.refl true
private theorem adjRaw539 :
    ((predecessorsFrom code539 vertices539 edges539).toList == adj539.toList) = true :=
  Eq.refl true

private theorem adjChecked539 :
    (letI := codeOrder code539; indexedPredecessors code539.graph) = adj539 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code539 vertices539 increasingRaw539,
    beq_iff_eq.mp edgesRaw539]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw539)

private theorem strict539 :
    4 * codeD code539 < (Fintype.card code539.Vertex - 6) * codeC code539 :=
  MostafaFinal.strict_of_compact code539 adj539 witness539 scaled539 4
    adjChecked539.symm bfsRaw539 scoresRaw539 marginRaw539

private theorem decoded539 : decodeKey 4 [16, 288, 304, 547, 821] = some code539 := by
  have hserial : serialCode code539 = [16, 288, 304, 547, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code539 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 304, 547, 819],
  [16, 288, 304, 547, 820],
  [16, 288, 305, 547, 819],
  [17, 288, 304, 547, 819],
  [16, 288, 304, 547, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code535, code536, code537, code538, code539] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded535, decoded536, decoded537, decoded538, decoded539]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict535
  · exact strict536
  · exact strict537
  · exact strict538
  · exact strict539

end ScoreK4From0535To0540
