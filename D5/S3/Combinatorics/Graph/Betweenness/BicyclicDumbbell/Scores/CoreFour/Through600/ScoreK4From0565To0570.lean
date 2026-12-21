/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0565To0570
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

namespace ScoreK4From0565To0570

private def code565 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 1, 3, 3].get⟩
private def adj565 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 10, 12], [2, 5], [4, 8], [7, 9], [4, 8], [5, 11], [10, 12], [5, 11]]
private def witness565 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 4), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled565 : Vector Nat 13 := #v[0, 44, 188, 80, 110, 110, 128, 20, 2, 20, 20, 2, 20]
private def vertices565 : Vector code565.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code565.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code565.extra 4))⟩]
private def edges565 : List (code565.Vertex × code565.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code565.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code565.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code565.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code565.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code565.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code565.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code565.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code565.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code565.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code565.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw565 : bfsCheck 13 (adjData adj565) (witnessData witness565) = true :=
  Eq.refl true
private theorem scoresRaw565 : scoresCheck 13 4 (witnessData witness565) scaled565.toList = true :=
  Eq.refl true
private theorem marginRaw565 : marginCheck 13 (adjData adj565) scaled565.toList = true :=
  Eq.refl true
private theorem increasingRaw565 : increasing (vertices565.toList.map (vertexKey code565)) = true :=
  Eq.refl true
private theorem edgesRaw565 : ((orderedEdges code565) == edges565) = true :=
  Eq.refl true
private theorem adjRaw565 :
    ((predecessorsFrom code565 vertices565 edges565).toList == adj565.toList) = true :=
  Eq.refl true

private theorem adjChecked565 :
    (letI := codeOrder code565; indexedPredecessors code565.graph) = adj565 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code565 vertices565 increasingRaw565,
    beq_iff_eq.mp edgesRaw565]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw565)

private theorem strict565 :
    4 * codeD code565 < (Fintype.card code565.Vertex - 6) * codeC code565 :=
  MostafaFinal.strict_of_compact code565 adj565 witness565 scaled565 4
    adjChecked565.symm bfsRaw565 scoresRaw565 marginRaw565

private theorem decoded565 : decodeKey 4 [18, 288, 305, 547, 819] = some code565 := by
  have hserial : serialCode code565 = [18, 288, 305, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code565 (by decide) (by decide +kernel)

private def code566 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[3, 0, 0, 3, 3].get⟩
private def adj566 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 10, 12], [2, 3], [4, 8], [7, 9], [4, 8], [5, 11], [10, 12], [5, 11]]
private def witness566 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (4, 2), (2, 2), (4, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled566 : Vector Nat 13 := #v[0, 44, 192, 80, 110, 110, 108, 20, 2, 20, 20, 2, 20]
private def vertices566 : Vector code566.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code566.extra 4))⟩]
private def edges566 : List (code566.Vertex × code566.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code566.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code566.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code566.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code566.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code566.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code566.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code566.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code566.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code566.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw566 : bfsCheck 13 (adjData adj566) (witnessData witness566) = true :=
  Eq.refl true
private theorem scoresRaw566 : scoresCheck 13 4 (witnessData witness566) scaled566.toList = true :=
  Eq.refl true
private theorem marginRaw566 : marginCheck 13 (adjData adj566) scaled566.toList = true :=
  Eq.refl true
private theorem increasingRaw566 : increasing (vertices566.toList.map (vertexKey code566)) = true :=
  Eq.refl true
private theorem edgesRaw566 : ((orderedEdges code566) == edges566) = true :=
  Eq.refl true
private theorem adjRaw566 :
    ((predecessorsFrom code566 vertices566 edges566).toList == adj566.toList) = true :=
  Eq.refl true

private theorem adjChecked566 :
    (letI := codeOrder code566; indexedPredecessors code566.graph) = adj566 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code566 vertices566 increasingRaw566,
    beq_iff_eq.mp edgesRaw566]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw566)

private theorem strict566 :
    4 * codeD code566 < (Fintype.card code566.Vertex - 6) * codeC code566 :=
  MostafaFinal.strict_of_compact code566 adj566 witness566 scaled566 4
    adjChecked566.symm bfsRaw566 scoresRaw566 marginRaw566

private theorem decoded566 : decodeKey 4 [19, 288, 304, 547, 819] = some code566 := by
  have hserial : serialCode code566 = [19, 288, 304, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code566 (by decide) (by decide +kernel)

private def code567 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 7].get⟩
private def adj567 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 13], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness567 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (6, 2), (4, 2), (7, 2), (8, 4), (7, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled567 : Vector Nat 14 := #v[0, 176, 122, 186, 22, 2, 22, 78, 54, 30, 18, 30, 54, 78]
private def vertices567 : Vector code567.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code567.extra 4))⟩]
private def edges567 : List (code567.Vertex × code567.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code567.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code567.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code567.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw567 : bfsCheck 14 (adjData adj567) (witnessData witness567) = true :=
  Eq.refl true
private theorem scoresRaw567 : scoresCheck 14 4 (witnessData witness567) scaled567.toList = true :=
  Eq.refl true
private theorem marginRaw567 : marginCheck 14 (adjData adj567) scaled567.toList = true :=
  Eq.refl true
private theorem increasingRaw567 : increasing (vertices567.toList.map (vertexKey code567)) = true :=
  Eq.refl true
private theorem edgesRaw567 : ((orderedEdges code567) == edges567) = true :=
  Eq.refl true
private theorem adjRaw567 :
    ((predecessorsFrom code567 vertices567 edges567).toList == adj567.toList) = true :=
  Eq.refl true

private theorem adjChecked567 :
    (letI := codeOrder code567; indexedPredecessors code567.graph) = adj567 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code567 vertices567 increasingRaw567,
    beq_iff_eq.mp edgesRaw567]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw567)

private theorem strict567 :
    4 * codeD code567 < (Fintype.card code567.Vertex - 6) * codeC code567 :=
  MostafaFinal.strict_of_compact code567 adj567 witness567 scaled567 4
    adjChecked567.symm bfsRaw567 scoresRaw567 marginRaw567

private theorem decoded567 : decodeKey 4 [16, 288, 304, 547, 823] = some code567 := by
  have hserial : serialCode code567 = [16, 288, 304, 547, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code567 (by decide) (by decide +kernel)

private def code568 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 4, 6].get⟩
private def adj568 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 8, 13], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness568 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled568 : Vector Nat 14 := #v[0, 47, 37, 45, 10, 1, 1, 10, 17, 10, 3, 3, 10, 17]
private def vertices568 : Vector code568.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code568.extra 4))⟩]
private def edges568 : List (code568.Vertex × code568.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw568 : bfsCheck 14 (adjData adj568) (witnessData witness568) = true :=
  Eq.refl true
private theorem scoresRaw568 : scoresCheck 14 1 (witnessData witness568) scaled568.toList = true :=
  Eq.refl true
private theorem marginRaw568 : marginCheck 14 (adjData adj568) scaled568.toList = true :=
  Eq.refl true
private theorem increasingRaw568 : increasing (vertices568.toList.map (vertexKey code568)) = true :=
  Eq.refl true
private theorem edgesRaw568 : ((orderedEdges code568) == edges568) = true :=
  Eq.refl true
private theorem adjRaw568 :
    ((predecessorsFrom code568 vertices568 edges568).toList == adj568.toList) = true :=
  Eq.refl true

private theorem adjChecked568 :
    (letI := codeOrder code568; indexedPredecessors code568.graph) = adj568 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code568 vertices568 increasingRaw568,
    beq_iff_eq.mp edgesRaw568]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw568)

private theorem strict568 :
    4 * codeD code568 < (Fintype.card code568.Vertex - 6) * codeC code568 :=
  MostafaFinal.strict_of_compact code568 adj568 witness568 scaled568 1
    adjChecked568.symm bfsRaw568 scoresRaw568 marginRaw568

private theorem decoded568 : decodeKey 4 [16, 288, 304, 548, 822] = some code568 := by
  have hserial : serialCode code568 = [16, 288, 304, 548, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code568 (by decide) (by decide +kernel)

private def code569 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 5, 5].get⟩
private def adj569 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 8], [1, 9, 13], [2, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness569 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled569 : Vector Nat 14 := #v[0, 192, 168, 168, 56, 24, 8, 24, 56, 56, 24, 8, 24, 56]
private def vertices569 : Vector code569.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code569.extra 4))⟩]
private def edges569 : List (code569.Vertex × code569.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw569 : bfsCheck 14 (adjData adj569) (witnessData witness569) = true :=
  Eq.refl true
private theorem scoresRaw569 : scoresCheck 14 4 (witnessData witness569) scaled569.toList = true :=
  Eq.refl true
private theorem marginRaw569 : marginCheck 14 (adjData adj569) scaled569.toList = true :=
  Eq.refl true
private theorem increasingRaw569 : increasing (vertices569.toList.map (vertexKey code569)) = true :=
  Eq.refl true
private theorem edgesRaw569 : ((orderedEdges code569) == edges569) = true :=
  Eq.refl true
private theorem adjRaw569 :
    ((predecessorsFrom code569 vertices569 edges569).toList == adj569.toList) = true :=
  Eq.refl true

private theorem adjChecked569 :
    (letI := codeOrder code569; indexedPredecessors code569.graph) = adj569 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code569 vertices569 increasingRaw569,
    beq_iff_eq.mp edgesRaw569]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw569)

private theorem strict569 :
    4 * codeD code569 < (Fintype.card code569.Vertex - 6) * codeC code569 :=
  MostafaFinal.strict_of_compact code569 adj569 witness569 scaled569 4
    adjChecked569.symm bfsRaw569 scoresRaw569 marginRaw569

private theorem decoded569 : decodeKey 4 [16, 288, 304, 549, 821] = some code569 := by
  have hserial : serialCode code569 = [16, 288, 304, 549, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code569 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 288, 305, 547, 819],
  [19, 288, 304, 547, 819],
  [16, 288, 304, 547, 823],
  [16, 288, 304, 548, 822],
  [16, 288, 304, 549, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code565, code566, code567, code568, code569] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded565, decoded566, decoded567, decoded568, decoded569]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict565
  · exact strict566
  · exact strict567
  · exact strict568
  · exact strict569

end ScoreK4From0565To0570
