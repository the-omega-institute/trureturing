/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0570To0575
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

namespace ScoreK4From0570To0575

private def code570 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 3, 6].get⟩
private def adj570 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 8, 13], [1, 3], [2, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness570 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled570 : Vector Nat 14 := #v[0, 88, 61, 90, 84, 11, 1, 11, 34, 20, 6, 6, 20, 34]
private def vertices570 : Vector code570.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code570.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code570.extra 4))⟩]
private def edges570 : List (code570.Vertex × code570.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code570.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code570.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code570.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code570.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code570.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw570 : bfsCheck 14 (adjData adj570) (witnessData witness570) = true :=
  Eq.refl true
private theorem scoresRaw570 : scoresCheck 14 2 (witnessData witness570) scaled570.toList = true :=
  Eq.refl true
private theorem marginRaw570 : marginCheck 14 (adjData adj570) scaled570.toList = true :=
  Eq.refl true
private theorem increasingRaw570 : increasing (vertices570.toList.map (vertexKey code570)) = true :=
  Eq.refl true
private theorem edgesRaw570 : ((orderedEdges code570) == edges570) = true :=
  Eq.refl true
private theorem adjRaw570 :
    ((predecessorsFrom code570 vertices570 edges570).toList == adj570.toList) = true :=
  Eq.refl true

private theorem adjChecked570 :
    (letI := codeOrder code570; indexedPredecessors code570.graph) = adj570 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code570 vertices570 increasingRaw570,
    beq_iff_eq.mp edgesRaw570]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw570)

private theorem strict570 :
    4 * codeD code570 < (Fintype.card code570.Vertex - 6) * codeC code570 :=
  MostafaFinal.strict_of_compact code570 adj570 witness570 scaled570 2
    adjChecked570.symm bfsRaw570 scoresRaw570 marginRaw570

private theorem decoded570 : decodeKey 4 [16, 288, 305, 547, 822] = some code570 := by
  have hserial : serialCode code570 = [16, 288, 305, 547, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code570 (by decide) (by decide +kernel)

private def code571 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 4, 5].get⟩
private def adj571 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 9, 13], [1, 3], [2, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness571 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (6, 2), (3, 2), (4, 2), (7, 2), (8, 2), (8, 2), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled571 : Vector Nat 14 := #v[0, 94, 74, 84, 84, 20, 2, 2, 20, 28, 12, 4, 12, 28]
private def vertices571 : Vector code571.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code571.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code571.extra 4))⟩]
private def edges571 : List (code571.Vertex × code571.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code571.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code571.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code571.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code571.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code571.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code571.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code571.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code571.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code571.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code571.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code571.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw571 : bfsCheck 14 (adjData adj571) (witnessData witness571) = true :=
  Eq.refl true
private theorem scoresRaw571 : scoresCheck 14 2 (witnessData witness571) scaled571.toList = true :=
  Eq.refl true
private theorem marginRaw571 : marginCheck 14 (adjData adj571) scaled571.toList = true :=
  Eq.refl true
private theorem increasingRaw571 : increasing (vertices571.toList.map (vertexKey code571)) = true :=
  Eq.refl true
private theorem edgesRaw571 : ((orderedEdges code571) == edges571) = true :=
  Eq.refl true
private theorem adjRaw571 :
    ((predecessorsFrom code571 vertices571 edges571).toList == adj571.toList) = true :=
  Eq.refl true

private theorem adjChecked571 :
    (letI := codeOrder code571; indexedPredecessors code571.graph) = adj571 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code571 vertices571 increasingRaw571,
    beq_iff_eq.mp edgesRaw571]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw571)

private theorem strict571 :
    4 * codeD code571 < (Fintype.card code571.Vertex - 6) * codeC code571 :=
  MostafaFinal.strict_of_compact code571 adj571 witness571 scaled571 2
    adjChecked571.symm bfsRaw571 scoresRaw571 marginRaw571

private theorem decoded571 : decodeKey 4 [16, 288, 305, 548, 821] = some code571 := by
  have hserial : serialCode code571 = [16, 288, 305, 548, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code571 (by decide) (by decide +kernel)

private def code572 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 5, 4].get⟩
private def adj572 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 9], [4, 10, 13], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [11, 13], [3, 12]]
private def witness572 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled572 : Vector Nat 14 := #v[0, 96, 84, 74, 80, 28, 12, 4, 12, 28, 20, 2, 2, 20]
private def vertices572 : Vector code572.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code572.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code572.extra 4))⟩]
private def edges572 : List (code572.Vertex × code572.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code572.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code572.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code572.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code572.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code572.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code572.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code572.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code572.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code572.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code572.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code572.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw572 : bfsCheck 14 (adjData adj572) (witnessData witness572) = true :=
  Eq.refl true
private theorem scoresRaw572 : scoresCheck 14 2 (witnessData witness572) scaled572.toList = true :=
  Eq.refl true
private theorem marginRaw572 : marginCheck 14 (adjData adj572) scaled572.toList = true :=
  Eq.refl true
private theorem increasingRaw572 : increasing (vertices572.toList.map (vertexKey code572)) = true :=
  Eq.refl true
private theorem edgesRaw572 : ((orderedEdges code572) == edges572) = true :=
  Eq.refl true
private theorem adjRaw572 :
    ((predecessorsFrom code572 vertices572 edges572).toList == adj572.toList) = true :=
  Eq.refl true

private theorem adjChecked572 :
    (letI := codeOrder code572; indexedPredecessors code572.graph) = adj572 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code572 vertices572 increasingRaw572,
    beq_iff_eq.mp edgesRaw572]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw572)

private theorem strict572 :
    4 * codeD code572 < (Fintype.card code572.Vertex - 6) * codeC code572 :=
  MostafaFinal.strict_of_compact code572 adj572 witness572 scaled572 2
    adjChecked572.symm bfsRaw572 scoresRaw572 marginRaw572

private theorem decoded572 : decodeKey 4 [16, 288, 305, 549, 820] = some code572 := by
  have hserial : serialCode code572 = [16, 288, 305, 549, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code572 (by decide) (by decide +kernel)

private def code573 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 6, 3].get⟩
private def adj573 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 13], [4, 10, 12], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 13], [3, 11], [10, 12], [3, 11], [2, 9]]
private def witness573 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2), (5, 1)], #v[(5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1), (6, 2)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1)]]
private def scaled573 : Vector Nat 14 := #v[0, 94, 90, 61, 72, 34, 20, 6, 6, 20, 11, 1, 11, 34]
private def vertices573 : Vector code573.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code573.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code573.extra 3))⟩]
private def edges573 : List (code573.Vertex × code573.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code573.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code573.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code573.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code573.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code573.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw573 : bfsCheck 14 (adjData adj573) (witnessData witness573) = true :=
  Eq.refl true
private theorem scoresRaw573 : scoresCheck 14 2 (witnessData witness573) scaled573.toList = true :=
  Eq.refl true
private theorem marginRaw573 : marginCheck 14 (adjData adj573) scaled573.toList = true :=
  Eq.refl true
private theorem increasingRaw573 : increasing (vertices573.toList.map (vertexKey code573)) = true :=
  Eq.refl true
private theorem edgesRaw573 : ((orderedEdges code573) == edges573) = true :=
  Eq.refl true
private theorem adjRaw573 :
    ((predecessorsFrom code573 vertices573 edges573).toList == adj573.toList) = true :=
  Eq.refl true

private theorem adjChecked573 :
    (letI := codeOrder code573; indexedPredecessors code573.graph) = adj573 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code573 vertices573 increasingRaw573,
    beq_iff_eq.mp edgesRaw573]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw573)

private theorem strict573 :
    4 * codeD code573 < (Fintype.card code573.Vertex - 6) * codeC code573 :=
  MostafaFinal.strict_of_compact code573 adj573 witness573 scaled573 2
    adjChecked573.symm bfsRaw573 scoresRaw573 marginRaw573

private theorem decoded573 : decodeKey 4 [16, 288, 305, 550, 819] = some code573 := by
  have hserial : serialCode code573 = [16, 288, 305, 550, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code573 (by decide) (by decide +kernel)

private def code574 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 3, 5].get⟩
private def adj574 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 9, 13], [1, 5], [3, 4], [2, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]
private def witness574 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (7, 2), (3, 2), (5, 2), (4, 2), (8, 2), (9, 4), (8, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled574 : Vector Nat 14 := #v[0, 176, 122, 168, 168, 168, 22, 2, 22, 56, 24, 8, 24, 56]
private def vertices574 : Vector code574.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code574.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code574.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code574.extra 4))⟩]
private def edges574 : List (code574.Vertex × code574.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code574.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code574.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code574.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code574.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code574.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code574.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code574.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code574.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code574.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code574.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code574.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code574.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw574 : bfsCheck 14 (adjData adj574) (witnessData witness574) = true :=
  Eq.refl true
private theorem scoresRaw574 : scoresCheck 14 4 (witnessData witness574) scaled574.toList = true :=
  Eq.refl true
private theorem marginRaw574 : marginCheck 14 (adjData adj574) scaled574.toList = true :=
  Eq.refl true
private theorem increasingRaw574 : increasing (vertices574.toList.map (vertexKey code574)) = true :=
  Eq.refl true
private theorem edgesRaw574 : ((orderedEdges code574) == edges574) = true :=
  Eq.refl true
private theorem adjRaw574 :
    ((predecessorsFrom code574 vertices574 edges574).toList == adj574.toList) = true :=
  Eq.refl true

private theorem adjChecked574 :
    (letI := codeOrder code574; indexedPredecessors code574.graph) = adj574 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code574 vertices574 increasingRaw574,
    beq_iff_eq.mp edgesRaw574]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw574)

private theorem strict574 :
    4 * codeD code574 < (Fintype.card code574.Vertex - 6) * codeC code574 :=
  MostafaFinal.strict_of_compact code574 adj574 witness574 scaled574 4
    adjChecked574.symm bfsRaw574 scoresRaw574 marginRaw574

private theorem decoded574 : decodeKey 4 [16, 288, 306, 547, 821] = some code574 := by
  have hserial : serialCode code574 = [16, 288, 306, 547, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code574 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 288, 305, 547, 822],
  [16, 288, 305, 548, 821],
  [16, 288, 305, 549, 820],
  [16, 288, 305, 550, 819],
  [16, 288, 306, 547, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code570, code571, code572, code573, code574] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded570, decoded571, decoded572, decoded573, decoded574]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict570
  · exact strict571
  · exact strict572
  · exact strict573
  · exact strict574

end ScoreK4From0570To0575
