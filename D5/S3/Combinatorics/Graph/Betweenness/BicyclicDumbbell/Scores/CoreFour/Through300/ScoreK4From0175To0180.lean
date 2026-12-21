/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0175To0180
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

namespace ScoreK4From0175To0180

private def code175 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 3, 0, 3].get⟩
private def adj175 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 10, 12], [2, 8], [7, 9], [4, 8], [6, 11], [10, 12], [6, 11]]
private def witness175 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (4, 2), (2, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled175 : Vector Nat 13 := #v[0, 44, 124, 80, 142, 98, 110, 26, 22, 32, 20, 2, 20]
private def vertices175 : Vector code175.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code175.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code175.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code175.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code175.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code175.extra 4))⟩]
private def edges175 : List (code175.Vertex × code175.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code175.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code175.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code175.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code175.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code175.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code175.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code175.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code175.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code175.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code175.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code175.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw175 : bfsCheck 13 (adjData adj175) (witnessData witness175) = true :=
  Eq.refl true
private theorem scoresRaw175 : scoresCheck 13 4 (witnessData witness175) scaled175.toList = true :=
  Eq.refl true
private theorem marginRaw175 : marginCheck 13 (adjData adj175) scaled175.toList = true :=
  Eq.refl true
private theorem increasingRaw175 : increasing (vertices175.toList.map (vertexKey code175)) = true :=
  Eq.refl true
private theorem edgesRaw175 : ((orderedEdges code175) == edges175) = true :=
  Eq.refl true
private theorem adjRaw175 :
    ((predecessorsFrom code175 vertices175 edges175).toList == adj175.toList) = true :=
  Eq.refl true

private theorem adjChecked175 :
    (letI := codeOrder code175; indexedPredecessors code175.graph) = adj175 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code175 vertices175 increasingRaw175,
    beq_iff_eq.mp edgesRaw175]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw175)

private theorem strict175 :
    4 * codeD code175 < (Fintype.card code175.Vertex - 6) * codeC code175 :=
  MostafaFinal.strict_of_compact code175 adj175 witness175 scaled175 4
    adjChecked175.symm bfsRaw175 scoresRaw175 marginRaw175

private theorem decoded175 : decodeKey 4 [18, 289, 291, 560, 819] = some code175 := by
  have hserial : serialCode code175 = [18, 289, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code175 (by decide) (by decide +kernel)

private def code176 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 2, 2, 0, 3].get⟩
private def adj176 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 9], [2, 7], [4, 10, 12], [4, 5], [2, 9], [4, 8], [6, 11], [10, 12], [6, 11]]
private def witness176 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (4, 1), (7, 2), (5, 1), (4, 1), (5, 1), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (6, 4), (7, 4), (3, 2), (5, 2), (2, 2), (4, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled176 : Vector Nat 13 := #v[0, 44, 116, 80, 136, 58, 110, 62, 58, 62, 20, 2, 20]
private def vertices176 : Vector code176.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code176.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code176.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code176.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code176.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code176.extra 4))⟩]
private def edges176 : List (code176.Vertex × code176.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code176.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code176.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code176.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code176.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code176.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code176.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code176.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code176.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code176.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code176.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw176 : bfsCheck 13 (adjData adj176) (witnessData witness176) = true :=
  Eq.refl true
private theorem scoresRaw176 : scoresCheck 13 4 (witnessData witness176) scaled176.toList = true :=
  Eq.refl true
private theorem marginRaw176 : marginCheck 13 (adjData adj176) scaled176.toList = true :=
  Eq.refl true
private theorem increasingRaw176 : increasing (vertices176.toList.map (vertexKey code176)) = true :=
  Eq.refl true
private theorem edgesRaw176 : ((orderedEdges code176) == edges176) = true :=
  Eq.refl true
private theorem adjRaw176 :
    ((predecessorsFrom code176 vertices176 edges176).toList == adj176.toList) = true :=
  Eq.refl true

private theorem adjChecked176 :
    (letI := codeOrder code176; indexedPredecessors code176.graph) = adj176 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code176 vertices176 increasingRaw176,
    beq_iff_eq.mp edgesRaw176]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw176)

private theorem strict176 :
    4 * codeD code176 < (Fintype.card code176.Vertex - 6) * codeC code176 :=
  MostafaFinal.strict_of_compact code176 adj176 witness176 scaled176 4
    adjChecked176.symm bfsRaw176 scoresRaw176 marginRaw176

private theorem decoded176 : decodeKey 4 [18, 290, 290, 560, 819] = some code176 := by
  have hserial : serialCode code176 = [18, 290, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code176 (by decide) (by decide +kernel)

private def code177 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 0, 4].get⟩
private def adj177 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 9, 12], [2, 3], [2, 8], [4, 7], [5, 10], [9, 11], [10, 12], [5, 11]]
private def witness177 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (3, 2), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled177 : Vector Nat 13 := #v[0, 22, 70, 40, 75, 66, 54, 5, 6, 18, 2, 2, 18]
private def vertices177 : Vector code177.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code177.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code177.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code177.extra 4))⟩]
private def edges177 : List (code177.Vertex × code177.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code177.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code177.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code177.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code177.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code177.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code177.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code177.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code177.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code177.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code177.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code177.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw177 : bfsCheck 13 (adjData adj177) (witnessData witness177) = true :=
  Eq.refl true
private theorem scoresRaw177 : scoresCheck 13 2 (witnessData witness177) scaled177.toList = true :=
  Eq.refl true
private theorem marginRaw177 : marginCheck 13 (adjData adj177) scaled177.toList = true :=
  Eq.refl true
private theorem increasingRaw177 : increasing (vertices177.toList.map (vertexKey code177)) = true :=
  Eq.refl true
private theorem edgesRaw177 : ((orderedEdges code177) == edges177) = true :=
  Eq.refl true
private theorem adjRaw177 :
    ((predecessorsFrom code177 vertices177 edges177).toList == adj177.toList) = true :=
  Eq.refl true

private theorem adjChecked177 :
    (letI := codeOrder code177; indexedPredecessors code177.graph) = adj177 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code177 vertices177 increasingRaw177,
    beq_iff_eq.mp edgesRaw177]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw177)

private theorem strict177 :
    4 * codeD code177 < (Fintype.card code177.Vertex - 6) * codeC code177 :=
  MostafaFinal.strict_of_compact code177 adj177 witness177 scaled177 2
    adjChecked177.symm bfsRaw177 scoresRaw177 marginRaw177

private theorem decoded177 : decodeKey 4 [19, 288, 290, 560, 820] = some code177 := by
  have hserial : serialCode code177 = [19, 288, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code177 (by decide) (by decide +kernel)

private def code178 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 1, 3].get⟩
private def adj178 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [9, 10, 12], [2, 3], [2, 8], [4, 7], [4, 5], [5, 11], [10, 12], [5, 11]]
private def witness178 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 2), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (4, 2), (2, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 1), (3, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 2), (2, 2), (6, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled178 : Vector Nat 13 := #v[0, 44, 140, 80, 150, 110, 108, 10, 12, 128, 20, 2, 20]
private def vertices178 : Vector code178.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code178.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code178.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code178.extra 4))⟩]
private def edges178 : List (code178.Vertex × code178.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code178.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code178.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code178.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code178.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code178.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code178.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code178.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code178.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code178.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code178.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw178 : bfsCheck 13 (adjData adj178) (witnessData witness178) = true :=
  Eq.refl true
private theorem scoresRaw178 : scoresCheck 13 4 (witnessData witness178) scaled178.toList = true :=
  Eq.refl true
private theorem marginRaw178 : marginCheck 13 (adjData adj178) scaled178.toList = true :=
  Eq.refl true
private theorem increasingRaw178 : increasing (vertices178.toList.map (vertexKey code178)) = true :=
  Eq.refl true
private theorem edgesRaw178 : ((orderedEdges code178) == edges178) = true :=
  Eq.refl true
private theorem adjRaw178 :
    ((predecessorsFrom code178 vertices178 edges178).toList == adj178.toList) = true :=
  Eq.refl true

private theorem adjChecked178 :
    (letI := codeOrder code178; indexedPredecessors code178.graph) = adj178 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code178 vertices178 increasingRaw178,
    beq_iff_eq.mp edgesRaw178]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw178)

private theorem strict178 :
    4 * codeD code178 < (Fintype.card code178.Vertex - 6) * codeC code178 :=
  MostafaFinal.strict_of_compact code178 adj178 witness178 scaled178 4
    adjChecked178.symm bfsRaw178 scoresRaw178 marginRaw178

private theorem decoded178 : decodeKey 4 [19, 288, 290, 561, 819] = some code178 := by
  have hserial : serialCode code178 = [19, 288, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code178 (by decide) (by decide +kernel)

private def code179 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 3, 0, 3].get⟩
private def adj179 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 10, 12], [2, 3], [2, 8], [7, 9], [4, 8], [5, 11], [10, 12], [5, 11]]
private def witness179 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (2, 2), (5, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled179 : Vector Nat 13 := #v[0, 22, 74, 40, 74, 55, 54, 10, 2, 10, 10, 1, 10]
private def vertices179 : Vector code179.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code179.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code179.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code179.extra 4))⟩]
private def edges179 : List (code179.Vertex × code179.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code179.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code179.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code179.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code179.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code179.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code179.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code179.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code179.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code179.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code179.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw179 : bfsCheck 13 (adjData adj179) (witnessData witness179) = true :=
  Eq.refl true
private theorem scoresRaw179 : scoresCheck 13 2 (witnessData witness179) scaled179.toList = true :=
  Eq.refl true
private theorem marginRaw179 : marginCheck 13 (adjData adj179) scaled179.toList = true :=
  Eq.refl true
private theorem increasingRaw179 : increasing (vertices179.toList.map (vertexKey code179)) = true :=
  Eq.refl true
private theorem edgesRaw179 : ((orderedEdges code179) == edges179) = true :=
  Eq.refl true
private theorem adjRaw179 :
    ((predecessorsFrom code179 vertices179 edges179).toList == adj179.toList) = true :=
  Eq.refl true

private theorem adjChecked179 :
    (letI := codeOrder code179; indexedPredecessors code179.graph) = adj179 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code179 vertices179 increasingRaw179,
    beq_iff_eq.mp edgesRaw179]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw179)

private theorem strict179 :
    4 * codeD code179 < (Fintype.card code179.Vertex - 6) * codeC code179 :=
  MostafaFinal.strict_of_compact code179 adj179 witness179 scaled179 2
    adjChecked179.symm bfsRaw179 scoresRaw179 marginRaw179

private theorem decoded179 : decodeKey 4 [19, 288, 291, 560, 819] = some code179 := by
  have hserial : serialCode code179 = [19, 288, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code179 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 289, 291, 560, 819],
  [18, 290, 290, 560, 819],
  [19, 288, 290, 560, 820],
  [19, 288, 290, 561, 819],
  [19, 288, 291, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code175, code176, code177, code178, code179] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded175, decoded176, decoded177, decoded178, decoded179]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict175
  · exact strict176
  · exact strict177
  · exact strict178
  · exact strict179

end ScoreK4From0175To0180
