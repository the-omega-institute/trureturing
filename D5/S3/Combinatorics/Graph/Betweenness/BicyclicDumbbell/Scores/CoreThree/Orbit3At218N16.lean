/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At218N16
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit3Full
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify the strict native score inequalities for a consecutive block of core-order 3 keys. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.ScoreListAssembly

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Orbit3At218N16

private def code218 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 0, 5].get⟩
private def adj218 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 8, 12], [2, 6], [5, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness218 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (4, 2), (3, 2), (5, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled218 : Vector Nat 13 := #v[0, 44, 110, 80, 196, 20, 2, 20, 50, 22, 8, 22, 50]
private theorem bfs218 : bfsCheck 13 (adjData adj218) (witnessData witness218) = true := Eq.refl true
private theorem scores218 : scoresCheck 13 4 (witnessData witness218) scaled218.toList = true := Eq.refl true
private theorem margin218 : marginCheck 13 (adjData adj218) scaled218.toList = true := Eq.refl true
private def vertices218 : Vector code218.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code218.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code218.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code218.extra 3))⟩]
private def edges218 : List (code218.Vertex × code218.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code218.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code218.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code218.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code218.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code218.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code218.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inl 2)]
private theorem increasing218 : MostafaCompact.increasing (vertices218.toList.map (vertexKey code218)) = true := Eq.refl true
private theorem verticesChecked218 : (letI := codeOrder code218; vertexVector code218.Vertex) = vertices218 :=
  vertexVector_of_increasing code218 vertices218 increasing218
private theorem edgesChecked218 : ((orderedEdges code218) == edges218) = true := Eq.refl true
private theorem adjRaw218 : ((predecessorsFrom code218 vertices218 edges218).toList == adj218.toList) = true := Eq.refl true
private theorem adjChecked218 : (letI := codeOrder code218; indexedPredecessors code218.graph) = adj218 := by
  rw [← predecessorsFrom_eq, verticesChecked218, beq_iff_eq.mp edgesChecked218]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw218)
private theorem checked218 :
    4 * codeD code218 < (Fintype.card code218.Vertex - 6) * codeC code218 :=
  MostafaFinal.strict_of_compact code218 adj218 witness218 scaled218 4
    adjChecked218.symm bfs218 scores218 margin218

private theorem key218 : MostafaFinal.ScoresOn 3 [[34, 275, 288, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code218 [34, 275, 288, 549] (Eq.refl [34, 275, 288, 549]) (by decide) (by decide +kernel) checked218


private def code219 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 1, 4].get⟩
private def adj219 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 4], [3, 8, 9, 12], [2, 6], [5, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness219 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled219 : Vector Nat 13 := #v[0, 22, 55, 40, 96, 10, 1, 10, 64, 18, 2, 2, 18]
private theorem bfs219 : bfsCheck 13 (adjData adj219) (witnessData witness219) = true := Eq.refl true
private theorem scores219 : scoresCheck 13 2 (witnessData witness219) scaled219.toList = true := Eq.refl true
private theorem margin219 : marginCheck 13 (adjData adj219) scaled219.toList = true := Eq.refl true
private def vertices219 : Vector code219.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code219.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code219.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code219.extra 3))⟩]
private def edges219 : List (code219.Vertex × code219.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code219.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code219.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code219.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code219.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code219.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code219.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inl 2)]
private theorem increasing219 : MostafaCompact.increasing (vertices219.toList.map (vertexKey code219)) = true := Eq.refl true
private theorem verticesChecked219 : (letI := codeOrder code219; vertexVector code219.Vertex) = vertices219 :=
  vertexVector_of_increasing code219 vertices219 increasing219
private theorem edgesChecked219 : ((orderedEdges code219) == edges219) = true := Eq.refl true
private theorem adjRaw219 : ((predecessorsFrom code219 vertices219 edges219).toList == adj219.toList) = true := Eq.refl true
private theorem adjChecked219 : (letI := codeOrder code219; indexedPredecessors code219.graph) = adj219 := by
  rw [← predecessorsFrom_eq, verticesChecked219, beq_iff_eq.mp edgesChecked219]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw219)
private theorem checked219 :
    4 * codeD code219 < (Fintype.card code219.Vertex - 6) * codeC code219 :=
  MostafaFinal.strict_of_compact code219 adj219 witness219 scaled219 2
    adjChecked219.symm bfs219 scores219 margin219

private theorem key219 : MostafaFinal.ScoresOn 3 [[34, 275, 289, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code219 [34, 275, 289, 548] (Eq.refl [34, 275, 289, 548]) (by decide) (by decide +kernel) checked219


private def code220 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 2, 3].get⟩
private def adj220 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 4], [3, 9, 10, 12], [2, 6], [5, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [4, 11]]
private def witness220 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (5, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (2, 2), (6, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled220 : Vector Nat 13 := #v[0, 44, 110, 80, 182, 20, 2, 20, 128, 140, 20, 2, 20]
private theorem bfs220 : bfsCheck 13 (adjData adj220) (witnessData witness220) = true := Eq.refl true
private theorem scores220 : scoresCheck 13 4 (witnessData witness220) scaled220.toList = true := Eq.refl true
private theorem margin220 : marginCheck 13 (adjData adj220) scaled220.toList = true := Eq.refl true
private def vertices220 : Vector code220.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code220.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code220.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩]
private def edges220 : List (code220.Vertex × code220.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code220.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code220.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code220.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code220.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code220.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code220.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inl 2)]
private theorem increasing220 : MostafaCompact.increasing (vertices220.toList.map (vertexKey code220)) = true := Eq.refl true
private theorem verticesChecked220 : (letI := codeOrder code220; vertexVector code220.Vertex) = vertices220 :=
  vertexVector_of_increasing code220 vertices220 increasing220
private theorem edgesChecked220 : ((orderedEdges code220) == edges220) = true := Eq.refl true
private theorem adjRaw220 : ((predecessorsFrom code220 vertices220 edges220).toList == adj220.toList) = true := Eq.refl true
private theorem adjChecked220 : (letI := codeOrder code220; indexedPredecessors code220.graph) = adj220 := by
  rw [← predecessorsFrom_eq, verticesChecked220, beq_iff_eq.mp edgesChecked220]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw220)
private theorem checked220 :
    4 * codeD code220 < (Fintype.card code220.Vertex - 6) * codeC code220 :=
  MostafaFinal.strict_of_compact code220 adj220 witness220 scaled220 4
    adjChecked220.symm bfs220 scores220 margin220

private theorem key220 : MostafaFinal.ScoresOn 3 [[34, 275, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code220 [34, 275, 290, 547] (Eq.refl [34, 275, 290, 547]) (by decide) (by decide +kernel) checked220


private def code221 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 4, 0, 4].get⟩
private def adj221 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 8], [1, 4], [2, 3, 9, 12], [2, 6], [5, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness221 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled221 : Vector Nat 13 := #v[0, 11, 33, 20, 48, 9, 1, 1, 9, 9, 1, 1, 9]
private theorem bfs221 : bfsCheck 13 (adjData adj221) (witnessData witness221) = true := Eq.refl true
private theorem scores221 : scoresCheck 13 1 (witnessData witness221) scaled221.toList = true := Eq.refl true
private theorem margin221 : marginCheck 13 (adjData adj221) scaled221.toList = true := Eq.refl true
private def vertices221 : Vector code221.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code221.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code221.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code221.extra 3))⟩]
private def edges221 : List (code221.Vertex × code221.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code221.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code221.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code221.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code221.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code221.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code221.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code221.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code221.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code221.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code221.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code221.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inl 2)]
private theorem increasing221 : MostafaCompact.increasing (vertices221.toList.map (vertexKey code221)) = true := Eq.refl true
private theorem verticesChecked221 : (letI := codeOrder code221; vertexVector code221.Vertex) = vertices221 :=
  vertexVector_of_increasing code221 vertices221 increasing221
private theorem edgesChecked221 : ((orderedEdges code221) == edges221) = true := Eq.refl true
private theorem adjRaw221 : ((predecessorsFrom code221 vertices221 edges221).toList == adj221.toList) = true := Eq.refl true
private theorem adjChecked221 : (letI := codeOrder code221; indexedPredecessors code221.graph) = adj221 := by
  rw [← predecessorsFrom_eq, verticesChecked221, beq_iff_eq.mp edgesChecked221]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw221)
private theorem checked221 :
    4 * codeD code221 < (Fintype.card code221.Vertex - 6) * codeC code221 :=
  MostafaFinal.strict_of_compact code221 adj221 witness221 scaled221 1
    adjChecked221.symm bfs221 scores221 margin221

private theorem key221 : MostafaFinal.ScoresOn 3 [[34, 276, 288, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code221 [34, 276, 288, 548] (Eq.refl [34, 276, 288, 548]) (by decide) (by decide +kernel) checked221


private def code222 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 4, 1, 3].get⟩
private def adj222 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 9], [1, 4], [3, 8, 10, 12], [2, 6], [5, 7], [6, 9], [2, 4], [2, 7], [4, 11], [10, 12], [4, 11]]
private def witness222 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (4, 1), (6, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled222 : Vector Nat 13 := #v[0, 22, 66, 40, 91, 18, 2, 2, 70, 18, 10, 1, 10]
private theorem bfs222 : bfsCheck 13 (adjData adj222) (witnessData witness222) = true := Eq.refl true
private theorem scores222 : scoresCheck 13 2 (witnessData witness222) scaled222.toList = true := Eq.refl true
private theorem margin222 : marginCheck 13 (adjData adj222) scaled222.toList = true := Eq.refl true
private def vertices222 : Vector code222.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code222.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code222.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code222.extra 3))⟩]
private def edges222 : List (code222.Vertex × code222.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code222.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code222.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code222.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code222.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code222.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code222.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code222.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code222.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code222.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inl 2)]
private theorem increasing222 : MostafaCompact.increasing (vertices222.toList.map (vertexKey code222)) = true := Eq.refl true
private theorem verticesChecked222 : (letI := codeOrder code222; vertexVector code222.Vertex) = vertices222 :=
  vertexVector_of_increasing code222 vertices222 increasing222
private theorem edgesChecked222 : ((orderedEdges code222) == edges222) = true := Eq.refl true
private theorem adjRaw222 : ((predecessorsFrom code222 vertices222 edges222).toList == adj222.toList) = true := Eq.refl true
private theorem adjChecked222 : (letI := codeOrder code222; indexedPredecessors code222.graph) = adj222 := by
  rw [← predecessorsFrom_eq, verticesChecked222, beq_iff_eq.mp edgesChecked222]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw222)
private theorem checked222 :
    4 * codeD code222 < (Fintype.card code222.Vertex - 6) * codeC code222 :=
  MostafaFinal.strict_of_compact code222 adj222 witness222 scaled222 2
    adjChecked222.symm bfs222 scores222 margin222

private theorem key222 : MostafaFinal.ScoresOn 3 [[34, 276, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code222 [34, 276, 289, 547] (Eq.refl [34, 276, 289, 547]) (by decide) (by decide +kernel) checked222


private def code223 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 5, 0, 3].get⟩
private def adj223 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 12], [1, 4], [2, 3, 9, 11], [2, 6], [5, 7], [6, 8], [7, 12], [4, 10], [9, 11], [4, 10], [2, 8]]
private def witness223 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (4, 1), (5, 2), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]
private def scaled223 : Vector Nat 13 := #v[0, 44, 148, 80, 182, 50, 22, 8, 22, 20, 2, 20, 50]
private theorem bfs223 : bfsCheck 13 (adjData adj223) (witnessData witness223) = true := Eq.refl true
private theorem scores223 : scoresCheck 13 4 (witnessData witness223) scaled223.toList = true := Eq.refl true
private theorem margin223 : marginCheck 13 (adjData adj223) scaled223.toList = true := Eq.refl true
private def vertices223 : Vector code223.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code223.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code223.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code223.extra 1))⟩]
private def edges223 : List (code223.Vertex × code223.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code223.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code223.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code223.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code223.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code223.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inl 2)]
private theorem increasing223 : MostafaCompact.increasing (vertices223.toList.map (vertexKey code223)) = true := Eq.refl true
private theorem verticesChecked223 : (letI := codeOrder code223; vertexVector code223.Vertex) = vertices223 :=
  vertexVector_of_increasing code223 vertices223 increasing223
private theorem edgesChecked223 : ((orderedEdges code223) == edges223) = true := Eq.refl true
private theorem adjRaw223 : ((predecessorsFrom code223 vertices223 edges223).toList == adj223.toList) = true := Eq.refl true
private theorem adjChecked223 : (letI := codeOrder code223; indexedPredecessors code223.graph) = adj223 := by
  rw [← predecessorsFrom_eq, verticesChecked223, beq_iff_eq.mp edgesChecked223]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw223)
private theorem checked223 :
    4 * codeD code223 < (Fintype.card code223.Vertex - 6) * codeC code223 :=
  MostafaFinal.strict_of_compact code223 adj223 witness223 scaled223 4
    adjChecked223.symm bfs223 scores223 margin223

private theorem key223 : MostafaFinal.ScoresOn 3 [[34, 277, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code223 [34, 277, 288, 547] (Eq.refl [34, 277, 288, 547]) (by decide) (by decide +kernel) checked223


private def code224 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[3, 3, 0, 4].get⟩
private def adj224 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 8], [1, 7], [2, 7, 9, 12], [2, 6], [5, 8], [3, 4], [2, 6], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness224 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 2), (3, 1), (6, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 2), (2, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (1, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (3, 2), (1, 1), (0, 1), (4, 2), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 2), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (5, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (5, 2), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled224 : Vector Nat 13 := #v[0, 22, 55, 40, 98, 10, 1, 54, 10, 18, 2, 2, 18]
private theorem bfs224 : bfsCheck 13 (adjData adj224) (witnessData witness224) = true := Eq.refl true
private theorem scores224 : scoresCheck 13 2 (witnessData witness224) scaled224.toList = true := Eq.refl true
private theorem margin224 : marginCheck 13 (adjData adj224) scaled224.toList = true := Eq.refl true
private def vertices224 : Vector code224.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code224.extra 3))⟩]
private def edges224 : List (code224.Vertex × code224.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code224.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code224.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code224.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code224.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code224.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code224.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code224.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code224.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code224.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inl 2)]
private theorem increasing224 : MostafaCompact.increasing (vertices224.toList.map (vertexKey code224)) = true := Eq.refl true
private theorem verticesChecked224 : (letI := codeOrder code224; vertexVector code224.Vertex) = vertices224 :=
  vertexVector_of_increasing code224 vertices224 increasing224
private theorem edgesChecked224 : ((orderedEdges code224) == edges224) = true := Eq.refl true
private theorem adjRaw224 : ((predecessorsFrom code224 vertices224 edges224).toList == adj224.toList) = true := Eq.refl true
private theorem adjChecked224 : (letI := codeOrder code224; indexedPredecessors code224.graph) = adj224 := by
  rw [← predecessorsFrom_eq, verticesChecked224, beq_iff_eq.mp edgesChecked224]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw224)
private theorem checked224 :
    4 * codeD code224 < (Fintype.card code224.Vertex - 6) * codeC code224 :=
  MostafaFinal.strict_of_compact code224 adj224 witness224 scaled224 2
    adjChecked224.symm bfs224 scores224 margin224

private theorem key224 : MostafaFinal.ScoresOn 3 [[35, 275, 288, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code224 [35, 275, 288, 548] (Eq.refl [35, 275, 288, 548]) (by decide) (by decide +kernel) checked224


private def code225 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[3, 3, 1, 3].get⟩
private def adj225 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [7, 9, 10, 12], [2, 6], [5, 8], [3, 4], [2, 6], [2, 4], [4, 11], [10, 12], [4, 11]]
private def witness225 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (4, 1), (7, 1), (8, 2), (3, 1), (7, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (6, 1), (7, 2), (2, 1), (6, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 2), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (5, 1), (6, 2), (1, 1), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (0, 1), (1, 1), (4, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (4, 2), (1, 1), (0, 1), (5, 2), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (4, 1), (5, 2), (0, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 2), (1, 1), (4, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (4, 2), (2, 2), (5, 2), (6, 4), (3, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled225 : Vector Nat 13 := #v[0, 44, 110, 80, 190, 20, 2, 108, 20, 128, 20, 2, 20]
private theorem bfs225 : bfsCheck 13 (adjData adj225) (witnessData witness225) = true := Eq.refl true
private theorem scores225 : scoresCheck 13 4 (witnessData witness225) scaled225.toList = true := Eq.refl true
private theorem margin225 : marginCheck 13 (adjData adj225) scaled225.toList = true := Eq.refl true
private def vertices225 : Vector code225.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code225.extra 3))⟩]
private def edges225 : List (code225.Vertex × code225.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code225.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code225.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code225.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code225.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code225.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code225.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code225.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inl 2)]
private theorem increasing225 : MostafaCompact.increasing (vertices225.toList.map (vertexKey code225)) = true := Eq.refl true
private theorem verticesChecked225 : (letI := codeOrder code225; vertexVector code225.Vertex) = vertices225 :=
  vertexVector_of_increasing code225 vertices225 increasing225
private theorem edgesChecked225 : ((orderedEdges code225) == edges225) = true := Eq.refl true
private theorem adjRaw225 : ((predecessorsFrom code225 vertices225 edges225).toList == adj225.toList) = true := Eq.refl true
private theorem adjChecked225 : (letI := codeOrder code225; indexedPredecessors code225.graph) = adj225 := by
  rw [← predecessorsFrom_eq, verticesChecked225, beq_iff_eq.mp edgesChecked225]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw225)
private theorem checked225 :
    4 * codeD code225 < (Fintype.card code225.Vertex - 6) * codeC code225 :=
  MostafaFinal.strict_of_compact code225 adj225 witness225 scaled225 4
    adjChecked225.symm bfs225 scores225 margin225

private theorem key225 : MostafaFinal.ScoresOn 3 [[35, 275, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code225 [35, 275, 289, 547] (Eq.refl [35, 275, 289, 547]) (by decide) (by decide +kernel) checked225


private def code226 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[3, 4, 0, 3].get⟩
private def adj226 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 9], [1, 7], [2, 7, 10, 12], [2, 6], [5, 8], [3, 4], [6, 9], [2, 8], [4, 11], [10, 12], [4, 11]]
private def witness226 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 1), (3, 1), (7, 1), (6, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 1), (2, 1), (6, 1), (5, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (1, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (0, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (5, 2), (3, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled226 : Vector Nat 13 := #v[0, 22, 66, 40, 95, 18, 2, 54, 2, 18, 10, 1, 10]
private theorem bfs226 : bfsCheck 13 (adjData adj226) (witnessData witness226) = true := Eq.refl true
private theorem scores226 : scoresCheck 13 2 (witnessData witness226) scaled226.toList = true := Eq.refl true
private theorem margin226 : marginCheck 13 (adjData adj226) scaled226.toList = true := Eq.refl true
private def vertices226 : Vector code226.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code226.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code226.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code226.extra 3))⟩]
private def edges226 : List (code226.Vertex × code226.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code226.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code226.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code226.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code226.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code226.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code226.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code226.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code226.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code226.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code226.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code226.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code226.extra 3))⟩, Sum.inl 2)]
private theorem increasing226 : MostafaCompact.increasing (vertices226.toList.map (vertexKey code226)) = true := Eq.refl true
private theorem verticesChecked226 : (letI := codeOrder code226; vertexVector code226.Vertex) = vertices226 :=
  vertexVector_of_increasing code226 vertices226 increasing226
private theorem edgesChecked226 : ((orderedEdges code226) == edges226) = true := Eq.refl true
private theorem adjRaw226 : ((predecessorsFrom code226 vertices226 edges226).toList == adj226.toList) = true := Eq.refl true
private theorem adjChecked226 : (letI := codeOrder code226; indexedPredecessors code226.graph) = adj226 := by
  rw [← predecessorsFrom_eq, verticesChecked226, beq_iff_eq.mp edgesChecked226]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw226)
private theorem checked226 :
    4 * codeD code226 < (Fintype.card code226.Vertex - 6) * codeC code226 :=
  MostafaFinal.strict_of_compact code226 adj226 witness226 scaled226 2
    adjChecked226.symm bfs226 scores226 margin226

private theorem key226 : MostafaFinal.ScoresOn 3 [[35, 276, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code226 [35, 276, 288, 547] (Eq.refl [35, 276, 288, 547]) (by decide) (by decide +kernel) checked226


private def code227 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[4, 3, 0, 3].get⟩
private def adj227 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 8], [1, 7], [2, 9, 10, 12], [2, 6], [5, 8], [3, 9], [2, 6], [4, 7], [4, 11], [10, 12], [4, 11]]
private def witness227 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (7, 1), (8, 2), (3, 1), (7, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (6, 1), (7, 2), (2, 1), (6, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (2, 2), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (5, 1), (6, 2), (1, 1), (5, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (3, 2), (1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (4, 2), (5, 4), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (0, 1), (4, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 2), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (5, 4), (4, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled227 : Vector Nat 13 := #v[0, 44, 110, 80, 190, 20, 2, 108, 20, 128, 20, 2, 20]
private theorem bfs227 : bfsCheck 13 (adjData adj227) (witnessData witness227) = true := Eq.refl true
private theorem scores227 : scoresCheck 13 4 (witnessData witness227) scaled227.toList = true := Eq.refl true
private theorem margin227 : marginCheck 13 (adjData adj227) scaled227.toList = true := Eq.refl true
private def vertices227 : Vector code227.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code227.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code227.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code227.extra 3))⟩]
private def edges227 : List (code227.Vertex × code227.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code227.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code227.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code227.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code227.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code227.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code227.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code227.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code227.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code227.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code227.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code227.extra 3))⟩, Sum.inl 2)]
private theorem increasing227 : MostafaCompact.increasing (vertices227.toList.map (vertexKey code227)) = true := Eq.refl true
private theorem verticesChecked227 : (letI := codeOrder code227; vertexVector code227.Vertex) = vertices227 :=
  vertexVector_of_increasing code227 vertices227 increasing227
private theorem edgesChecked227 : ((orderedEdges code227) == edges227) = true := Eq.refl true
private theorem adjRaw227 : ((predecessorsFrom code227 vertices227 edges227).toList == adj227.toList) = true := Eq.refl true
private theorem adjChecked227 : (letI := codeOrder code227; indexedPredecessors code227.graph) = adj227 := by
  rw [← predecessorsFrom_eq, verticesChecked227, beq_iff_eq.mp edgesChecked227]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw227)
private theorem checked227 :
    4 * codeD code227 < (Fintype.card code227.Vertex - 6) * codeC code227 :=
  MostafaFinal.strict_of_compact code227 adj227 witness227 scaled227 4
    adjChecked227.symm bfs227 scores227 margin227

private theorem key227 : MostafaFinal.ScoresOn 3 [[36, 275, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code227 [36, 275, 288, 547] (Eq.refl [36, 275, 288, 547]) (by decide) (by decide +kernel) checked227


private def code228 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 1, 6].get⟩
private def adj228 : Vector (List (Fin 10)) 10 := #v[[2], [2, 3, 4], [0, 1, 3, 9], [1, 2], [1, 5], [4, 6], [5, 7], [6, 8], [7, 9], [2, 8]]
private def witness228 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled228 : Vector Nat 10 := #v[0, 20, 31, 0, 16, 12, 9, 10, 14, 18]
private theorem bfs228 : bfsCheck 10 (adjData adj228) (witnessData witness228) = true := Eq.refl true
private theorem scores228 : scoresCheck 10 2 (witnessData witness228) scaled228.toList = true := Eq.refl true
private theorem margin228 : marginCheck 10 (adjData adj228) scaled228.toList = true := Eq.refl true
private def vertices228 : Vector code228.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code228.extra 3))⟩]
private def edges228 : List (code228.Vertex × code228.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inl 2)]
private theorem increasing228 : MostafaCompact.increasing (vertices228.toList.map (vertexKey code228)) = true := Eq.refl true
private theorem verticesChecked228 : (letI := codeOrder code228; vertexVector code228.Vertex) = vertices228 :=
  vertexVector_of_increasing code228 vertices228 increasing228
private theorem edgesChecked228 : ((orderedEdges code228) == edges228) = true := Eq.refl true
private theorem adjRaw228 : ((predecessorsFrom code228 vertices228 edges228).toList == adj228.toList) = true := Eq.refl true
private theorem adjChecked228 : (letI := codeOrder code228; indexedPredecessors code228.graph) = adj228 := by
  rw [← predecessorsFrom_eq, verticesChecked228, beq_iff_eq.mp edgesChecked228]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw228)
private theorem checked228 :
    4 * codeD code228 < (Fintype.card code228.Vertex - 6) * codeC code228 :=
  MostafaFinal.strict_of_compact code228 adj228 witness228 scaled228 2
    adjChecked228.symm bfs228 scores228 margin228

private theorem key228 : MostafaFinal.ScoresOn 3 [[32, 288, 289, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code228 [32, 288, 289, 294] (Eq.refl [32, 288, 289, 294]) (by decide) (by decide +kernel) checked228


private def code229 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 2, 5].get⟩
private def adj229 : Vector (List (Fin 10)) 10 := #v[[2], [2, 3, 5], [0, 1, 4, 9], [1, 4], [2, 3], [1, 6], [5, 7], [6, 8], [7, 9], [2, 8]]
private def witness229 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled229 : Vector Nat 10 := #v[0, 24, 35, 3, 4, 14, 8, 6, 10, 16]
private theorem bfs229 : bfsCheck 10 (adjData adj229) (witnessData witness229) = true := Eq.refl true
private theorem scores229 : scoresCheck 10 2 (witnessData witness229) scaled229.toList = true := Eq.refl true
private theorem margin229 : marginCheck 10 (adjData adj229) scaled229.toList = true := Eq.refl true
private def vertices229 : Vector code229.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code229.extra 3))⟩]
private def edges229 : List (code229.Vertex × code229.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inl 2)]
private theorem increasing229 : MostafaCompact.increasing (vertices229.toList.map (vertexKey code229)) = true := Eq.refl true
private theorem verticesChecked229 : (letI := codeOrder code229; vertexVector code229.Vertex) = vertices229 :=
  vertexVector_of_increasing code229 vertices229 increasing229
private theorem edgesChecked229 : ((orderedEdges code229) == edges229) = true := Eq.refl true
private theorem adjRaw229 : ((predecessorsFrom code229 vertices229 edges229).toList == adj229.toList) = true := Eq.refl true
private theorem adjChecked229 : (letI := codeOrder code229; indexedPredecessors code229.graph) = adj229 := by
  rw [← predecessorsFrom_eq, verticesChecked229, beq_iff_eq.mp edgesChecked229]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw229)
private theorem checked229 :
    4 * codeD code229 < (Fintype.card code229.Vertex - 6) * codeC code229 :=
  MostafaFinal.strict_of_compact code229 adj229 witness229 scaled229 2
    adjChecked229.symm bfs229 scores229 margin229

private theorem key229 : MostafaFinal.ScoresOn 3 [[32, 288, 290, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code229 [32, 288, 290, 293] (Eq.refl [32, 288, 290, 293]) (by decide) (by decide +kernel) checked229


private def code230 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 3, 4].get⟩
private def adj230 : Vector (List (Fin 10)) 10 := #v[[2], [2, 3, 6], [0, 1, 5, 9], [1, 4], [3, 5], [2, 4], [1, 7], [6, 8], [7, 9], [2, 8]]
private def witness230 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (2, 1), (3, 2), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 2), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled230 : Vector Nat 10 := #v[0, 26, 37, 6, 2, 8, 11, 5, 6, 13]
private theorem bfs230 : bfsCheck 10 (adjData adj230) (witnessData witness230) = true := Eq.refl true
private theorem scores230 : scoresCheck 10 2 (witnessData witness230) scaled230.toList = true := Eq.refl true
private theorem margin230 : marginCheck 10 (adjData adj230) scaled230.toList = true := Eq.refl true
private def vertices230 : Vector code230.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code230.extra 3))⟩]
private def edges230 : List (code230.Vertex × code230.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code230.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inl 2)]
private theorem increasing230 : MostafaCompact.increasing (vertices230.toList.map (vertexKey code230)) = true := Eq.refl true
private theorem verticesChecked230 : (letI := codeOrder code230; vertexVector code230.Vertex) = vertices230 :=
  vertexVector_of_increasing code230 vertices230 increasing230
private theorem edgesChecked230 : ((orderedEdges code230) == edges230) = true := Eq.refl true
private theorem adjRaw230 : ((predecessorsFrom code230 vertices230 edges230).toList == adj230.toList) = true := Eq.refl true
private theorem adjChecked230 : (letI := codeOrder code230; indexedPredecessors code230.graph) = adj230 := by
  rw [← predecessorsFrom_eq, verticesChecked230, beq_iff_eq.mp edgesChecked230]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw230)
private theorem checked230 :
    4 * codeD code230 < (Fintype.card code230.Vertex - 6) * codeC code230 :=
  MostafaFinal.strict_of_compact code230 adj230 witness230 scaled230 2
    adjChecked230.symm bfs230 scores230 margin230

private theorem key230 : MostafaFinal.ScoresOn 3 [[32, 288, 291, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code230 [32, 288, 291, 292] (Eq.refl [32, 288, 291, 292]) (by decide) (by decide +kernel) checked230


private def code231 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 1, 5].get⟩
private def adj231 : Vector (List (Fin 10)) 10 := #v[[2], [3, 4, 5], [0, 3, 4, 9], [1, 2], [1, 2], [1, 6], [5, 7], [6, 8], [7, 9], [2, 8]]
private def witness231 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 3), (2, 1), (4, 3), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled231 : Vector Nat 10 := #v[0, 57, 95, 23, 23, 40, 28, 26, 36, 50]
private theorem bfs231 : bfsCheck 10 (adjData adj231) (witnessData witness231) = true := Eq.refl true
private theorem scores231 : scoresCheck 10 6 (witnessData witness231) scaled231.toList = true := Eq.refl true
private theorem margin231 : marginCheck 10 (adjData adj231) scaled231.toList = true := Eq.refl true
private def vertices231 : Vector code231.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code231.extra 3))⟩]
private def edges231 : List (code231.Vertex × code231.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code231.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code231.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code231.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code231.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code231.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inl 2)]
private theorem increasing231 : MostafaCompact.increasing (vertices231.toList.map (vertexKey code231)) = true := Eq.refl true
private theorem verticesChecked231 : (letI := codeOrder code231; vertexVector code231.Vertex) = vertices231 :=
  vertexVector_of_increasing code231 vertices231 increasing231
private theorem edgesChecked231 : ((orderedEdges code231) == edges231) = true := Eq.refl true
private theorem adjRaw231 : ((predecessorsFrom code231 vertices231 edges231).toList == adj231.toList) = true := Eq.refl true
private theorem adjChecked231 : (letI := codeOrder code231; indexedPredecessors code231.graph) = adj231 := by
  rw [← predecessorsFrom_eq, verticesChecked231, beq_iff_eq.mp edgesChecked231]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw231)
private theorem checked231 :
    4 * codeD code231 < (Fintype.card code231.Vertex - 6) * codeC code231 :=
  MostafaFinal.strict_of_compact code231 adj231 witness231 scaled231 6
    adjChecked231.symm bfs231 scores231 margin231

private theorem key231 : MostafaFinal.ScoresOn 3 [[32, 289, 289, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code231 [32, 289, 289, 293] (Eq.refl [32, 289, 289, 293]) (by decide) (by decide +kernel) checked231


private def code232 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 2, 4].get⟩
private def adj232 : Vector (List (Fin 10)) 10 := #v[[2], [3, 4, 6], [0, 3, 5, 9], [1, 2], [1, 5], [2, 4], [1, 7], [6, 8], [7, 9], [2, 8]]
private def witness232 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled232 : Vector Nat 10 := #v[0, 18, 32, 10, 5, 7, 10, 7, 9, 14]
private theorem bfs232 : bfsCheck 10 (adjData adj232) (witnessData witness232) = true := Eq.refl true
private theorem scores232 : scoresCheck 10 2 (witnessData witness232) scaled232.toList = true := Eq.refl true
private theorem margin232 : marginCheck 10 (adjData adj232) scaled232.toList = true := Eq.refl true
private def vertices232 : Vector code232.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code232.extra 3))⟩]
private def edges232 : List (code232.Vertex × code232.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code232.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code232.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code232.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inl 2)]
private theorem increasing232 : MostafaCompact.increasing (vertices232.toList.map (vertexKey code232)) = true := Eq.refl true
private theorem verticesChecked232 : (letI := codeOrder code232; vertexVector code232.Vertex) = vertices232 :=
  vertexVector_of_increasing code232 vertices232 increasing232
private theorem edgesChecked232 : ((orderedEdges code232) == edges232) = true := Eq.refl true
private theorem adjRaw232 : ((predecessorsFrom code232 vertices232 edges232).toList == adj232.toList) = true := Eq.refl true
private theorem adjChecked232 : (letI := codeOrder code232; indexedPredecessors code232.graph) = adj232 := by
  rw [← predecessorsFrom_eq, verticesChecked232, beq_iff_eq.mp edgesChecked232]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw232)
private theorem checked232 :
    4 * codeD code232 < (Fintype.card code232.Vertex - 6) * codeC code232 :=
  MostafaFinal.strict_of_compact code232 adj232 witness232 scaled232 2
    adjChecked232.symm bfs232 scores232 margin232

private theorem key232 : MostafaFinal.ScoresOn 3 [[32, 289, 290, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code232 [32, 289, 290, 292] (Eq.refl [32, 289, 290, 292]) (by decide) (by decide +kernel) checked232


private def code233 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 3, 3].get⟩
private def adj233 : Vector (List (Fin 10)) 10 := #v[[2], [3, 4, 7], [0, 3, 6, 9], [1, 2], [1, 5], [4, 6], [2, 5], [1, 8], [7, 9], [2, 8]]
private def witness233 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled233 : Vector Nat 10 := #v[0, 59, 101, 34, 23, 19, 32, 23, 19, 32]
private theorem bfs233 : bfsCheck 10 (adjData adj233) (witnessData witness233) = true := Eq.refl true
private theorem scores233 : scoresCheck 10 6 (witnessData witness233) scaled233.toList = true := Eq.refl true
private theorem margin233 : marginCheck 10 (adjData adj233) scaled233.toList = true := Eq.refl true
private def vertices233 : Vector code233.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code233.extra 3))⟩]
private def edges233 : List (code233.Vertex × code233.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code233.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inl 2)]
private theorem increasing233 : MostafaCompact.increasing (vertices233.toList.map (vertexKey code233)) = true := Eq.refl true
private theorem verticesChecked233 : (letI := codeOrder code233; vertexVector code233.Vertex) = vertices233 :=
  vertexVector_of_increasing code233 vertices233 increasing233
private theorem edgesChecked233 : ((orderedEdges code233) == edges233) = true := Eq.refl true
private theorem adjRaw233 : ((predecessorsFrom code233 vertices233 edges233).toList == adj233.toList) = true := Eq.refl true
private theorem adjChecked233 : (letI := codeOrder code233; indexedPredecessors code233.graph) = adj233 := by
  rw [← predecessorsFrom_eq, verticesChecked233, beq_iff_eq.mp edgesChecked233]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw233)
private theorem checked233 :
    4 * codeD code233 < (Fintype.card code233.Vertex - 6) * codeC code233 :=
  MostafaFinal.strict_of_compact code233 adj233 witness233 scaled233 6
    adjChecked233.symm bfs233 scores233 margin233

private theorem key233 : MostafaFinal.ScoresOn 3 [[32, 289, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code233 [32, 289, 291, 291] (Eq.refl [32, 289, 291, 291]) (by decide) (by decide +kernel) checked233

def keys : List (List ℕ) := [[34, 275, 288, 549],
  [34, 275, 289, 548],
  [34, 275, 290, 547],
  [34, 276, 288, 548],
  [34, 276, 289, 547],
  [34, 277, 288, 547],
  [35, 275, 288, 548],
  [35, 275, 289, 547],
  [35, 276, 288, 547],
  [36, 275, 288, 547],
  [32, 288, 289, 294],
  [32, 288, 290, 293],
  [32, 288, 291, 292],
  [32, 289, 289, 293],
  [32, 289, 290, 292],
  [32, 289, 291, 291]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key218, MostafaFinal.scoresOn_append.mpr
        ⟨key219, MostafaFinal.scoresOn_append.mpr
          ⟨key220, MostafaFinal.scoresOn_append.mpr
            ⟨key221, MostafaFinal.scoresOn_append.mpr
              ⟨key222, MostafaFinal.scoresOn_append.mpr
                ⟨key223, MostafaFinal.scoresOn_append.mpr
                  ⟨key224, MostafaFinal.scoresOn_append.mpr
                    ⟨key225, MostafaFinal.scoresOn_append.mpr
                      ⟨key226, MostafaFinal.scoresOn_append.mpr
                        ⟨key227, MostafaFinal.scoresOn_append.mpr
                          ⟨key228, MostafaFinal.scoresOn_append.mpr
                            ⟨key229, MostafaFinal.scoresOn_append.mpr
                              ⟨key230, MostafaFinal.scoresOn_append.mpr
                                ⟨key231, MostafaFinal.scoresOn_append.mpr
                                  ⟨key232, key233⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At218N16
