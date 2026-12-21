/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0545To0550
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

namespace ScoreK4From0545To0550

private def code545 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 3, 4].get⟩
private def adj545 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 8, 11], [3, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [4, 10]]
private def witness545 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled545 : Vector Nat 12 := #v[0, 20, 76, 49, 58, 9, 1, 9, 16, 2, 2, 16]
private def vertices545 : Vector code545.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code545.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code545.extra 4))⟩]
private def edges545 : List (code545.Vertex × code545.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code545.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code545.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code545.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code545.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code545.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code545.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code545.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code545.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code545.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw545 : bfsCheck 12 (adjData adj545) (witnessData witness545) = true :=
  Eq.refl true
private theorem scoresRaw545 : scoresCheck 12 2 (witnessData witness545) scaled545.toList = true :=
  Eq.refl true
private theorem marginRaw545 : marginCheck 12 (adjData adj545) scaled545.toList = true :=
  Eq.refl true
private theorem increasingRaw545 : increasing (vertices545.toList.map (vertexKey code545)) = true :=
  Eq.refl true
private theorem edgesRaw545 : ((orderedEdges code545) == edges545) = true :=
  Eq.refl true
private theorem adjRaw545 :
    ((predecessorsFrom code545 vertices545 edges545).toList == adj545.toList) = true :=
  Eq.refl true

private theorem adjChecked545 :
    (letI := codeOrder code545; indexedPredecessors code545.graph) = adj545 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code545 vertices545 increasingRaw545,
    beq_iff_eq.mp edgesRaw545]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw545)

private theorem strict545 :
    4 * codeD code545 < (Fintype.card code545.Vertex - 6) * codeC code545 :=
  MostafaFinal.strict_of_compact code545 adj545 witness545 scaled545 2
    adjChecked545.symm bfsRaw545 scoresRaw545 marginRaw545

private theorem decoded545 : decodeKey 4 [17, 288, 304, 547, 820] = some code545 := by
  have hserial : serialCode code545 = [17, 288, 304, 547, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code545 (by decide) (by decide +kernel)

private def code546 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 3, 3].get⟩
private def adj546 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 9, 11], [2, 4], [3, 7], [6, 8], [3, 7], [4, 10], [9, 11], [4, 10]]
private def witness546 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 4), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled546 : Vector Nat 12 := #v[0, 40, 152, 98, 98, 112, 18, 2, 18, 18, 2, 18]
private def vertices546 : Vector code546.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code546.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code546.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code546.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code546.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code546.extra 4))⟩]
private def edges546 : List (code546.Vertex × code546.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code546.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code546.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code546.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code546.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code546.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code546.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code546.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code546.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code546.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code546.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code546.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code546.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code546.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw546 : bfsCheck 12 (adjData adj546) (witnessData witness546) = true :=
  Eq.refl true
private theorem scoresRaw546 : scoresCheck 12 4 (witnessData witness546) scaled546.toList = true :=
  Eq.refl true
private theorem marginRaw546 : marginCheck 12 (adjData adj546) scaled546.toList = true :=
  Eq.refl true
private theorem increasingRaw546 : increasing (vertices546.toList.map (vertexKey code546)) = true :=
  Eq.refl true
private theorem edgesRaw546 : ((orderedEdges code546) == edges546) = true :=
  Eq.refl true
private theorem adjRaw546 :
    ((predecessorsFrom code546 vertices546 edges546).toList == adj546.toList) = true :=
  Eq.refl true

private theorem adjChecked546 :
    (letI := codeOrder code546; indexedPredecessors code546.graph) = adj546 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code546 vertices546 increasingRaw546,
    beq_iff_eq.mp edgesRaw546]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw546)

private theorem strict546 :
    4 * codeD code546 < (Fintype.card code546.Vertex - 6) * codeC code546 :=
  MostafaFinal.strict_of_compact code546 adj546 witness546 scaled546 4
    adjChecked546.symm bfsRaw546 scoresRaw546 marginRaw546

private theorem decoded546 : decodeKey 4 [17, 288, 305, 547, 819] = some code546 := by
  have hserial : serialCode code546 = [17, 288, 305, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code546 (by decide) (by decide +kernel)

private def code547 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 0, 3, 3].get⟩
private def adj547 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 9, 11], [4, 7], [6, 8], [4, 7], [5, 10], [9, 11], [5, 10]]
private def witness547 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (4, 2), (2, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled547 : Vector Nat 12 := #v[0, 40, 160, 72, 98, 98, 18, 2, 18, 18, 2, 18]
private def vertices547 : Vector code547.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code547.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code547.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code547.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code547.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code547.extra 4))⟩]
private def edges547 : List (code547.Vertex × code547.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code547.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code547.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code547.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code547.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code547.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code547.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code547.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code547.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code547.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code547.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code547.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code547.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code547.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw547 : bfsCheck 12 (adjData adj547) (witnessData witness547) = true :=
  Eq.refl true
private theorem scoresRaw547 : scoresCheck 12 4 (witnessData witness547) scaled547.toList = true :=
  Eq.refl true
private theorem marginRaw547 : marginCheck 12 (adjData adj547) scaled547.toList = true :=
  Eq.refl true
private theorem increasingRaw547 : increasing (vertices547.toList.map (vertexKey code547)) = true :=
  Eq.refl true
private theorem edgesRaw547 : ((orderedEdges code547) == edges547) = true :=
  Eq.refl true
private theorem adjRaw547 :
    ((predecessorsFrom code547 vertices547 edges547).toList == adj547.toList) = true :=
  Eq.refl true

private theorem adjChecked547 :
    (letI := codeOrder code547; indexedPredecessors code547.graph) = adj547 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code547 vertices547 increasingRaw547,
    beq_iff_eq.mp edgesRaw547]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw547)

private theorem strict547 :
    4 * codeD code547 < (Fintype.card code547.Vertex - 6) * codeC code547 :=
  MostafaFinal.strict_of_compact code547 adj547 witness547 scaled547 4
    adjChecked547.symm bfsRaw547 scoresRaw547 marginRaw547

private theorem decoded547 : decodeKey 4 [18, 288, 304, 547, 819] = some code547 := by
  have hserial : serialCode code547 = [18, 288, 304, 547, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code547 (by decide) (by decide +kernel)

private def code548 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 6].get⟩
private def adj548 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 12], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness548 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled548 : Vector Nat 13 := #v[0, 78, 55, 78, 10, 1, 10, 30, 18, 6, 6, 18, 30]
private def vertices548 : Vector code548.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code548.extra 4))⟩]
private def edges548 : List (code548.Vertex × code548.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code548.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code548.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code548.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw548 : bfsCheck 13 (adjData adj548) (witnessData witness548) = true :=
  Eq.refl true
private theorem scoresRaw548 : scoresCheck 13 2 (witnessData witness548) scaled548.toList = true :=
  Eq.refl true
private theorem marginRaw548 : marginCheck 13 (adjData adj548) scaled548.toList = true :=
  Eq.refl true
private theorem increasingRaw548 : increasing (vertices548.toList.map (vertexKey code548)) = true :=
  Eq.refl true
private theorem edgesRaw548 : ((orderedEdges code548) == edges548) = true :=
  Eq.refl true
private theorem adjRaw548 :
    ((predecessorsFrom code548 vertices548 edges548).toList == adj548.toList) = true :=
  Eq.refl true

private theorem adjChecked548 :
    (letI := codeOrder code548; indexedPredecessors code548.graph) = adj548 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code548 vertices548 increasingRaw548,
    beq_iff_eq.mp edgesRaw548]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw548)

private theorem strict548 :
    4 * codeD code548 < (Fintype.card code548.Vertex - 6) * codeC code548 :=
  MostafaFinal.strict_of_compact code548 adj548 witness548 scaled548 2
    adjChecked548.symm bfsRaw548 scoresRaw548 marginRaw548

private theorem decoded548 : decodeKey 4 [16, 288, 304, 547, 822] = some code548 := by
  have hserial : serialCode code548 = [16, 288, 304, 547, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code548 (by decide) (by decide +kernel)

private def code549 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 4, 5].get⟩
private def adj549 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 8, 12], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness549 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled549 : Vector Nat 13 := #v[0, 82, 66, 74, 18, 2, 2, 18, 25, 11, 4, 11, 25]
private def vertices549 : Vector code549.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code549.extra 4))⟩]
private def edges549 : List (code549.Vertex × code549.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code549.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code549.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code549.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code549.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code549.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code549.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code549.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code549.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code549.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw549 : bfsCheck 13 (adjData adj549) (witnessData witness549) = true :=
  Eq.refl true
private theorem scoresRaw549 : scoresCheck 13 2 (witnessData witness549) scaled549.toList = true :=
  Eq.refl true
private theorem marginRaw549 : marginCheck 13 (adjData adj549) scaled549.toList = true :=
  Eq.refl true
private theorem increasingRaw549 : increasing (vertices549.toList.map (vertexKey code549)) = true :=
  Eq.refl true
private theorem edgesRaw549 : ((orderedEdges code549) == edges549) = true :=
  Eq.refl true
private theorem adjRaw549 :
    ((predecessorsFrom code549 vertices549 edges549).toList == adj549.toList) = true :=
  Eq.refl true

private theorem adjChecked549 :
    (letI := codeOrder code549; indexedPredecessors code549.graph) = adj549 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code549 vertices549 increasingRaw549,
    beq_iff_eq.mp edgesRaw549]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw549)

private theorem strict549 :
    4 * codeD code549 < (Fintype.card code549.Vertex - 6) * codeC code549 :=
  MostafaFinal.strict_of_compact code549 adj549 witness549 scaled549 2
    adjChecked549.symm bfsRaw549 scoresRaw549 marginRaw549

private theorem decoded549 : decodeKey 4 [16, 288, 304, 548, 821] = some code549 := by
  have hserial : serialCode code549 = [16, 288, 304, 548, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code549 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 304, 547, 820],
  [17, 288, 305, 547, 819],
  [18, 288, 304, 547, 819],
  [16, 288, 304, 547, 822],
  [16, 288, 304, 548, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code545, code546, code547, code548, code549] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded545, decoded546, decoded547, decoded548, decoded549]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict545
  · exact strict546
  · exact strict547
  · exact strict548
  · exact strict549

end ScoreK4From0545To0550
