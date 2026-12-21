/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0265To0270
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

namespace ScoreK4From0265To0270

private def code265 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 1, 4].get⟩
private def adj265 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [9, 10, 13], [2, 7], [6, 8], [3, 7], [3, 5], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness265 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled265 : Vector Nat 14 := #v[0, 24, 54, 90, 52, 74, 10, 12, 22, 80, 20, 2, 2, 20]
private def vertices265 : Vector code265.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code265.extra 4))⟩]
private def edges265 : List (code265.Vertex × code265.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code265.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code265.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code265.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code265.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw265 : bfsCheck 14 (adjData adj265) (witnessData witness265) = true :=
  Eq.refl true
private theorem scoresRaw265 : scoresCheck 14 2 (witnessData witness265) scaled265.toList = true :=
  Eq.refl true
private theorem marginRaw265 : marginCheck 14 (adjData adj265) scaled265.toList = true :=
  Eq.refl true
private theorem increasingRaw265 : increasing (vertices265.toList.map (vertexKey code265)) = true :=
  Eq.refl true
private theorem edgesRaw265 : ((orderedEdges code265) == edges265) = true :=
  Eq.refl true
private theorem adjRaw265 :
    ((predecessorsFrom code265 vertices265 edges265).toList == adj265.toList) = true :=
  Eq.refl true

private theorem adjChecked265 :
    (letI := codeOrder code265; indexedPredecessors code265.graph) = adj265 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code265 vertices265 increasingRaw265,
    beq_iff_eq.mp edgesRaw265]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw265)

private theorem strict265 :
    4 * codeD code265 < (Fintype.card code265.Vertex - 6) * codeC code265 :=
  MostafaFinal.strict_of_compact code265 adj265 witness265 scaled265 2
    adjChecked265.symm bfsRaw265 scoresRaw265 marginRaw265

private theorem decoded265 : decodeKey 4 [17, 289, 291, 561, 820] = some code265 := by
  have hserial : serialCode code265 = [17, 289, 291, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code265 (by decide) (by decide +kernel)

private def code266 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 2, 3].get⟩
private def adj266 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [10, 11, 13], [2, 7], [6, 8], [3, 7], [3, 10], [5, 9], [5, 12], [11, 13], [5, 12]]
private def witness266 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (6, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (8, 4), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled266 : Vector Nat 14 := #v[0, 48, 108, 180, 104, 122, 20, 24, 44, 160, 144, 22, 2, 22]
private def vertices266 : Vector code266.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code266.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code266.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code266.extra 4))⟩]
private def edges266 : List (code266.Vertex × code266.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code266.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code266.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code266.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code266.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code266.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code266.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code266.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw266 : bfsCheck 14 (adjData adj266) (witnessData witness266) = true :=
  Eq.refl true
private theorem scoresRaw266 : scoresCheck 14 4 (witnessData witness266) scaled266.toList = true :=
  Eq.refl true
private theorem marginRaw266 : marginCheck 14 (adjData adj266) scaled266.toList = true :=
  Eq.refl true
private theorem increasingRaw266 : increasing (vertices266.toList.map (vertexKey code266)) = true :=
  Eq.refl true
private theorem edgesRaw266 : ((orderedEdges code266) == edges266) = true :=
  Eq.refl true
private theorem adjRaw266 :
    ((predecessorsFrom code266 vertices266 edges266).toList == adj266.toList) = true :=
  Eq.refl true

private theorem adjChecked266 :
    (letI := codeOrder code266; indexedPredecessors code266.graph) = adj266 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code266 vertices266 increasingRaw266,
    beq_iff_eq.mp edgesRaw266]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw266)

private theorem strict266 :
    4 * codeD code266 < (Fintype.card code266.Vertex - 6) * codeC code266 :=
  MostafaFinal.strict_of_compact code266 adj266 witness266 scaled266 4
    adjChecked266.symm bfsRaw266 scoresRaw266 marginRaw266

private theorem decoded266 : decodeKey 4 [17, 289, 291, 562, 819] = some code266 := by
  have hserial : serialCode code266 = [17, 289, 291, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code266 (by decide) (by decide +kernel)

private def code267 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 4, 0, 4].get⟩
private def adj267 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 10, 13], [2, 7], [6, 8], [7, 9], [3, 8], [5, 11], [10, 12], [11, 13], [5, 12]]
private def witness267 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled267 : Vector Nat 14 := #v[0, 12, 30, 45, 27, 37, 7, 5, 8, 13, 10, 1, 1, 10]
private def vertices267 : Vector code267.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code267.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code267.extra 4))⟩]
private def edges267 : List (code267.Vertex × code267.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code267.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code267.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code267.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code267.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code267.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code267.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code267.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code267.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code267.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw267 : bfsCheck 14 (adjData adj267) (witnessData witness267) = true :=
  Eq.refl true
private theorem scoresRaw267 : scoresCheck 14 1 (witnessData witness267) scaled267.toList = true :=
  Eq.refl true
private theorem marginRaw267 : marginCheck 14 (adjData adj267) scaled267.toList = true :=
  Eq.refl true
private theorem increasingRaw267 : increasing (vertices267.toList.map (vertexKey code267)) = true :=
  Eq.refl true
private theorem edgesRaw267 : ((orderedEdges code267) == edges267) = true :=
  Eq.refl true
private theorem adjRaw267 :
    ((predecessorsFrom code267 vertices267 edges267).toList == adj267.toList) = true :=
  Eq.refl true

private theorem adjChecked267 :
    (letI := codeOrder code267; indexedPredecessors code267.graph) = adj267 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code267 vertices267 increasingRaw267,
    beq_iff_eq.mp edgesRaw267]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw267)

private theorem strict267 :
    4 * codeD code267 < (Fintype.card code267.Vertex - 6) * codeC code267 :=
  MostafaFinal.strict_of_compact code267 adj267 witness267 scaled267 1
    adjChecked267.symm bfsRaw267 scoresRaw267 marginRaw267

private theorem decoded267 : decodeKey 4 [17, 289, 292, 560, 820] = some code267 := by
  have hserial : serialCode code267 = [17, 289, 292, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code267 (by decide) (by decide +kernel)

private def code268 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 4, 1, 3].get⟩
private def adj268 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 10], [2, 3], [10, 11, 13], [2, 7], [6, 8], [7, 9], [3, 8], [3, 5], [5, 12], [11, 13], [5, 12]]
private def witness268 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled268 : Vector Nat 14 := #v[0, 24, 60, 90, 54, 61, 14, 10, 16, 26, 72, 11, 1, 11]
private def vertices268 : Vector code268.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code268.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code268.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code268.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code268.extra 4))⟩]
private def edges268 : List (code268.Vertex × code268.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code268.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code268.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code268.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code268.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code268.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code268.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code268.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code268.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw268 : bfsCheck 14 (adjData adj268) (witnessData witness268) = true :=
  Eq.refl true
private theorem scoresRaw268 : scoresCheck 14 2 (witnessData witness268) scaled268.toList = true :=
  Eq.refl true
private theorem marginRaw268 : marginCheck 14 (adjData adj268) scaled268.toList = true :=
  Eq.refl true
private theorem increasingRaw268 : increasing (vertices268.toList.map (vertexKey code268)) = true :=
  Eq.refl true
private theorem edgesRaw268 : ((orderedEdges code268) == edges268) = true :=
  Eq.refl true
private theorem adjRaw268 :
    ((predecessorsFrom code268 vertices268 edges268).toList == adj268.toList) = true :=
  Eq.refl true

private theorem adjChecked268 :
    (letI := codeOrder code268; indexedPredecessors code268.graph) = adj268 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code268 vertices268 increasingRaw268,
    beq_iff_eq.mp edgesRaw268]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw268)

private theorem strict268 :
    4 * codeD code268 < (Fintype.card code268.Vertex - 6) * codeC code268 :=
  MostafaFinal.strict_of_compact code268 adj268 witness268 scaled268 2
    adjChecked268.symm bfsRaw268 scoresRaw268 marginRaw268

private theorem decoded268 : decodeKey 4 [17, 289, 292, 561, 819] = some code268 := by
  have hserial : serialCode code268 = [17, 289, 292, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code268 (by decide) (by decide +kernel)

private def code269 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 5, 0, 3].get⟩
private def adj269 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 10], [2, 3], [3, 11, 13], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9], [5, 12], [11, 13], [5, 12]]
private def witness269 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled269 : Vector Nat 14 := #v[0, 48, 130, 174, 110, 122, 46, 30, 30, 42, 62, 22, 2, 22]
private def vertices269 : Vector code269.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code269.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code269.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code269.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code269.extra 4))⟩]
private def edges269 : List (code269.Vertex × code269.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code269.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code269.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code269.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code269.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code269.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code269.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code269.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code269.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw269 : bfsCheck 14 (adjData adj269) (witnessData witness269) = true :=
  Eq.refl true
private theorem scoresRaw269 : scoresCheck 14 4 (witnessData witness269) scaled269.toList = true :=
  Eq.refl true
private theorem marginRaw269 : marginCheck 14 (adjData adj269) scaled269.toList = true :=
  Eq.refl true
private theorem increasingRaw269 : increasing (vertices269.toList.map (vertexKey code269)) = true :=
  Eq.refl true
private theorem edgesRaw269 : ((orderedEdges code269) == edges269) = true :=
  Eq.refl true
private theorem adjRaw269 :
    ((predecessorsFrom code269 vertices269 edges269).toList == adj269.toList) = true :=
  Eq.refl true

private theorem adjChecked269 :
    (letI := codeOrder code269; indexedPredecessors code269.graph) = adj269 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code269 vertices269 increasingRaw269,
    beq_iff_eq.mp edgesRaw269]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw269)

private theorem strict269 :
    4 * codeD code269 < (Fintype.card code269.Vertex - 6) * codeC code269 :=
  MostafaFinal.strict_of_compact code269 adj269 witness269 scaled269 4
    adjChecked269.symm bfsRaw269 scoresRaw269 marginRaw269

private theorem decoded269 : decodeKey 4 [17, 289, 293, 560, 819] = some code269 := by
  have hserial : serialCode code269 = [17, 289, 293, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code269 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 289, 291, 561, 820],
  [17, 289, 291, 562, 819],
  [17, 289, 292, 560, 820],
  [17, 289, 292, 561, 819],
  [17, 289, 293, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code265, code266, code267, code268, code269] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded265, decoded266, decoded267, decoded268, decoded269]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict265
  · exact strict266
  · exact strict267
  · exact strict268
  · exact strict269

end ScoreK4From0265To0270
