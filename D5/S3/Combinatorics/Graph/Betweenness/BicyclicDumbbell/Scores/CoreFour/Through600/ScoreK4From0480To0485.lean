/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0480To0485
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

namespace ScoreK4From0480To0485

private def code480 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 3, 2, 3].get⟩
private def adj480 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 10], [2, 4], [11, 12, 14], [2, 8], [7, 9], [4, 8], [4, 11], [6, 10], [6, 13], [12, 14], [6, 13]]
private def witness480 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (8, 1), (4, 1), (5, 1), (6, 2), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (0, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (6, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 2), (6, 2), (2, 2), (8, 4), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled480 : Vector Nat 15 := #v[0, 52, 152, 96, 206, 134, 134, 26, 26, 44, 180, 160, 24, 2, 24]
private def vertices480 : Vector code480.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code480.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code480.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code480.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code480.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code480.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code480.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code480.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code480.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code480.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code480.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code480.extra 4))⟩]
private def edges480 : List (code480.Vertex × code480.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code480.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code480.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code480.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code480.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code480.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code480.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code480.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code480.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code480.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code480.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code480.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code480.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code480.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code480.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code480.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code480.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code480.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code480.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code480.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code480.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code480.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code480.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw480 : bfsCheck 15 (adjData adj480) (witnessData witness480) = true :=
  Eq.refl true
private theorem scoresRaw480 : scoresCheck 15 4 (witnessData witness480) scaled480.toList = true :=
  Eq.refl true
private theorem marginRaw480 : marginCheck 15 (adjData adj480) scaled480.toList = true :=
  Eq.refl true
private theorem increasingRaw480 : increasing (vertices480.toList.map (vertexKey code480)) = true :=
  Eq.refl true
private theorem edgesRaw480 : ((orderedEdges code480) == edges480) = true :=
  Eq.refl true
private theorem adjRaw480 :
    ((predecessorsFrom code480 vertices480 edges480).toList == adj480.toList) = true :=
  Eq.refl true

private theorem adjChecked480 :
    (letI := codeOrder code480; indexedPredecessors code480.graph) = adj480 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code480 vertices480 increasingRaw480,
    beq_iff_eq.mp edgesRaw480]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw480)

private theorem strict480 :
    4 * codeD code480 < (Fintype.card code480.Vertex - 6) * codeC code480 :=
  MostafaFinal.strict_of_compact code480 adj480 witness480 scaled480 4
    adjChecked480.symm bfsRaw480 scoresRaw480 marginRaw480

private theorem decoded480 : decodeKey 4 [18, 289, 291, 562, 819] = some code480 := by
  have hserial : serialCode code480 = [18, 289, 291, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code480 (by decide) (by decide +kernel)

private def code481 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 4, 0, 4].get⟩
private def adj481 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 10], [2, 4], [4, 11, 14], [2, 8], [7, 9], [8, 10], [4, 9], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness481 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled481 : Vector Nat 15 := #v[0, 13, 41, 24, 51, 34, 41, 9, 6, 8, 13, 11, 1, 1, 11]
private def vertices481 : Vector code481.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code481.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code481.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code481.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code481.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code481.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code481.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code481.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code481.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code481.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code481.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code481.extra 4))⟩]
private def edges481 : List (code481.Vertex × code481.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code481.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code481.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code481.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code481.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code481.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code481.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code481.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code481.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code481.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code481.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code481.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code481.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code481.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code481.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code481.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code481.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code481.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code481.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code481.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code481.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code481.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code481.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw481 : bfsCheck 15 (adjData adj481) (witnessData witness481) = true :=
  Eq.refl true
private theorem scoresRaw481 : scoresCheck 15 1 (witnessData witness481) scaled481.toList = true :=
  Eq.refl true
private theorem marginRaw481 : marginCheck 15 (adjData adj481) scaled481.toList = true :=
  Eq.refl true
private theorem increasingRaw481 : increasing (vertices481.toList.map (vertexKey code481)) = true :=
  Eq.refl true
private theorem edgesRaw481 : ((orderedEdges code481) == edges481) = true :=
  Eq.refl true
private theorem adjRaw481 :
    ((predecessorsFrom code481 vertices481 edges481).toList == adj481.toList) = true :=
  Eq.refl true

private theorem adjChecked481 :
    (letI := codeOrder code481; indexedPredecessors code481.graph) = adj481 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code481 vertices481 increasingRaw481,
    beq_iff_eq.mp edgesRaw481]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw481)

private theorem strict481 :
    4 * codeD code481 < (Fintype.card code481.Vertex - 6) * codeC code481 :=
  MostafaFinal.strict_of_compact code481 adj481 witness481 scaled481 1
    adjChecked481.symm bfsRaw481 scoresRaw481 marginRaw481

private theorem decoded481 : decodeKey 4 [18, 289, 292, 560, 820] = some code481 := by
  have hserial : serialCode code481 = [18, 289, 292, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code481 (by decide) (by decide +kernel)

private def code482 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 4, 1, 3].get⟩
private def adj482 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 10, 11], [2, 4], [11, 12, 14], [2, 8], [7, 9], [8, 10], [4, 9], [4, 6], [6, 13], [12, 14], [6, 13]]
private def witness482 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled482 : Vector Nat 15 := #v[0, 26, 82, 48, 102, 68, 67, 18, 12, 16, 26, 80, 12, 1, 12]
private def vertices482 : Vector code482.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code482.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code482.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code482.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code482.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code482.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code482.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code482.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code482.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code482.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code482.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code482.extra 4))⟩]
private def edges482 : List (code482.Vertex × code482.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code482.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code482.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code482.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code482.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code482.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code482.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code482.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code482.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code482.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code482.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code482.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code482.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code482.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code482.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code482.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code482.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code482.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code482.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code482.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code482.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code482.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code482.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw482 : bfsCheck 15 (adjData adj482) (witnessData witness482) = true :=
  Eq.refl true
private theorem scoresRaw482 : scoresCheck 15 2 (witnessData witness482) scaled482.toList = true :=
  Eq.refl true
private theorem marginRaw482 : marginCheck 15 (adjData adj482) scaled482.toList = true :=
  Eq.refl true
private theorem increasingRaw482 : increasing (vertices482.toList.map (vertexKey code482)) = true :=
  Eq.refl true
private theorem edgesRaw482 : ((orderedEdges code482) == edges482) = true :=
  Eq.refl true
private theorem adjRaw482 :
    ((predecessorsFrom code482 vertices482 edges482).toList == adj482.toList) = true :=
  Eq.refl true

private theorem adjChecked482 :
    (letI := codeOrder code482; indexedPredecessors code482.graph) = adj482 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code482 vertices482 increasingRaw482,
    beq_iff_eq.mp edgesRaw482]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw482)

private theorem strict482 :
    4 * codeD code482 < (Fintype.card code482.Vertex - 6) * codeC code482 :=
  MostafaFinal.strict_of_compact code482 adj482 witness482 scaled482 2
    adjChecked482.symm bfsRaw482 scoresRaw482 marginRaw482

private theorem decoded482 : decodeKey 4 [18, 289, 292, 561, 819] = some code482 := by
  have hserial : serialCode code482 = [18, 289, 292, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code482 (by decide) (by decide +kernel)

private def code483 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 5, 0, 3].get⟩
private def adj483 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 11], [2, 4], [4, 12, 14], [2, 8], [7, 9], [8, 10], [9, 11], [4, 10], [6, 13], [12, 14], [6, 13]]
private def witness483 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled483 : Vector Nat 15 := #v[0, 52, 174, 96, 196, 136, 134, 56, 36, 32, 42, 64, 24, 2, 24]
private def vertices483 : Vector code483.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code483.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code483.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code483.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code483.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code483.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code483.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code483.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code483.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code483.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code483.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code483.extra 4))⟩]
private def edges483 : List (code483.Vertex × code483.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code483.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code483.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code483.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code483.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code483.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code483.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code483.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code483.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code483.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code483.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code483.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code483.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code483.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code483.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code483.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code483.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code483.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code483.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code483.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code483.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code483.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code483.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw483 : bfsCheck 15 (adjData adj483) (witnessData witness483) = true :=
  Eq.refl true
private theorem scoresRaw483 : scoresCheck 15 4 (witnessData witness483) scaled483.toList = true :=
  Eq.refl true
private theorem marginRaw483 : marginCheck 15 (adjData adj483) scaled483.toList = true :=
  Eq.refl true
private theorem increasingRaw483 : increasing (vertices483.toList.map (vertexKey code483)) = true :=
  Eq.refl true
private theorem edgesRaw483 : ((orderedEdges code483) == edges483) = true :=
  Eq.refl true
private theorem adjRaw483 :
    ((predecessorsFrom code483 vertices483 edges483).toList == adj483.toList) = true :=
  Eq.refl true

private theorem adjChecked483 :
    (letI := codeOrder code483; indexedPredecessors code483.graph) = adj483 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code483 vertices483 increasingRaw483,
    beq_iff_eq.mp edgesRaw483]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw483)

private theorem strict483 :
    4 * codeD code483 < (Fintype.card code483.Vertex - 6) * codeC code483 :=
  MostafaFinal.strict_of_compact code483 adj483 witness483 scaled483 4
    adjChecked483.symm bfsRaw483 scoresRaw483 marginRaw483

private theorem decoded483 : decodeKey 4 [18, 289, 293, 560, 819] = some code483 := by
  have hserial : serialCode code483 = [18, 289, 293, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code483 (by decide) (by decide +kernel)

private def code484 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 2, 2, 0, 5].get⟩
private def adj484 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 9], [2, 7], [4, 10, 14], [4, 5], [2, 9], [4, 8], [6, 11], [10, 12], [11, 13], [12, 14], [6, 13]]
private def witness484 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (4, 1), (7, 2), (5, 1), (4, 1), (5, 1), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 4), (9, 4), (7, 4), (8, 4), (4, 2), (6, 2), (3, 2), (5, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled484 : Vector Nat 15 := #v[0, 52, 140, 96, 200, 74, 188, 86, 74, 86, 62, 26, 8, 26, 62]
private def vertices484 : Vector code484.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code484.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code484.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code484.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code484.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code484.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code484.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code484.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code484.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code484.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code484.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code484.extra 4))⟩]
private def edges484 : List (code484.Vertex × code484.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code484.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code484.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code484.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code484.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code484.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code484.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code484.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code484.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code484.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code484.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code484.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code484.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code484.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code484.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code484.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code484.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code484.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code484.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code484.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code484.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code484.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code484.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw484 : bfsCheck 15 (adjData adj484) (witnessData witness484) = true :=
  Eq.refl true
private theorem scoresRaw484 : scoresCheck 15 4 (witnessData witness484) scaled484.toList = true :=
  Eq.refl true
private theorem marginRaw484 : marginCheck 15 (adjData adj484) scaled484.toList = true :=
  Eq.refl true
private theorem increasingRaw484 : increasing (vertices484.toList.map (vertexKey code484)) = true :=
  Eq.refl true
private theorem edgesRaw484 : ((orderedEdges code484) == edges484) = true :=
  Eq.refl true
private theorem adjRaw484 :
    ((predecessorsFrom code484 vertices484 edges484).toList == adj484.toList) = true :=
  Eq.refl true

private theorem adjChecked484 :
    (letI := codeOrder code484; indexedPredecessors code484.graph) = adj484 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code484 vertices484 increasingRaw484,
    beq_iff_eq.mp edgesRaw484]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw484)

private theorem strict484 :
    4 * codeD code484 < (Fintype.card code484.Vertex - 6) * codeC code484 :=
  MostafaFinal.strict_of_compact code484 adj484 witness484 scaled484 4
    adjChecked484.symm bfsRaw484 scoresRaw484 marginRaw484

private theorem decoded484 : decodeKey 4 [18, 290, 290, 560, 821] = some code484 := by
  have hserial : serialCode code484 = [18, 290, 290, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code484 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 289, 291, 562, 819],
  [18, 289, 292, 560, 820],
  [18, 289, 292, 561, 819],
  [18, 289, 293, 560, 819],
  [18, 290, 290, 560, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code480, code481, code482, code483, code484] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded480, decoded481, decoded482, decoded483, decoded484]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict480
  · exact strict481
  · exact strict482
  · exact strict483
  · exact strict484

end ScoreK4From0480To0485
