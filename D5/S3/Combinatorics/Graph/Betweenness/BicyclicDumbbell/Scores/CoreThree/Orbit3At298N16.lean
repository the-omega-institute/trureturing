/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At298N16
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
namespace Orbit3At298N16

private def code298 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 2, 2, 4].get⟩
private def adj298 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 8], [1, 5, 7, 11], [2, 5], [3, 4], [2, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10]]
private def witness298 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 3), (5, 3), (1, 1), (4, 3), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 3), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled298 : Vector Nat 12 := #v[0, 60, 72, 172, 35, 47, 35, 47, 38, 32, 44, 66]
private theorem bfs298 : bfsCheck 12 (adjData adj298) (witnessData witness298) = true := Eq.refl true
private theorem scores298 : scoresCheck 12 6 (witnessData witness298) scaled298.toList = true := Eq.refl true
private theorem margin298 : marginCheck 12 (adjData adj298) scaled298.toList = true := Eq.refl true
private def vertices298 : Vector code298.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code298.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code298.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code298.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code298.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code298.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code298.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code298.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code298.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code298.extra 3))⟩]
private def edges298 : List (code298.Vertex × code298.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code298.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code298.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code298.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code298.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code298.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code298.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code298.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code298.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code298.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code298.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code298.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code298.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code298.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code298.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code298.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code298.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code298.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code298.extra 3))⟩, Sum.inl 2)]
private theorem increasing298 : MostafaCompact.increasing (vertices298.toList.map (vertexKey code298)) = true := Eq.refl true
private theorem verticesChecked298 : (letI := codeOrder code298; vertexVector code298.Vertex) = vertices298 :=
  vertexVector_of_increasing code298 vertices298 increasing298
private theorem edgesChecked298 : ((orderedEdges code298) == edges298) = true := Eq.refl true
private theorem adjRaw298 : ((predecessorsFrom code298 vertices298 edges298).toList == adj298.toList) = true := Eq.refl true
private theorem adjChecked298 : (letI := codeOrder code298; indexedPredecessors code298.graph) = adj298 := by
  rw [← predecessorsFrom_eq, verticesChecked298, beq_iff_eq.mp edgesChecked298]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw298)
private theorem checked298 :
    4 * codeD code298 < (Fintype.card code298.Vertex - 6) * codeC code298 :=
  MostafaFinal.strict_of_compact code298 adj298 witness298 scaled298 6
    adjChecked298.symm bfs298 scores298 margin298

private theorem key298 : MostafaFinal.ScoresOn 3 [[33, 290, 290, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code298 [33, 290, 290, 292] (Eq.refl [33, 290, 290, 292]) (by decide) (by decide +kernel) checked298


private def code299 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 2, 3, 3].get⟩
private def adj299 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 9], [1, 5, 8, 11], [2, 5], [3, 4], [2, 7], [6, 8], [3, 7], [2, 10], [9, 11], [3, 10]]
private def witness299 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled299 : Vector Nat 12 := #v[0, 20, 21, 57, 12, 16, 10, 12, 18, 10, 12, 18]
private theorem bfs299 : bfsCheck 12 (adjData adj299) (witnessData witness299) = true := Eq.refl true
private theorem scores299 : scoresCheck 12 2 (witnessData witness299) scaled299.toList = true := Eq.refl true
private theorem margin299 : marginCheck 12 (adjData adj299) scaled299.toList = true := Eq.refl true
private def vertices299 : Vector code299.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code299.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code299.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code299.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code299.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code299.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code299.extra 3))⟩]
private def edges299 : List (code299.Vertex × code299.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code299.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code299.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code299.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code299.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code299.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code299.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code299.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code299.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code299.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code299.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code299.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code299.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code299.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code299.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code299.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code299.extra 3))⟩, Sum.inl 2)]
private theorem increasing299 : MostafaCompact.increasing (vertices299.toList.map (vertexKey code299)) = true := Eq.refl true
private theorem verticesChecked299 : (letI := codeOrder code299; vertexVector code299.Vertex) = vertices299 :=
  vertexVector_of_increasing code299 vertices299 increasing299
private theorem edgesChecked299 : ((orderedEdges code299) == edges299) = true := Eq.refl true
private theorem adjRaw299 : ((predecessorsFrom code299 vertices299 edges299).toList == adj299.toList) = true := Eq.refl true
private theorem adjChecked299 : (letI := codeOrder code299; indexedPredecessors code299.graph) = adj299 := by
  rw [← predecessorsFrom_eq, verticesChecked299, beq_iff_eq.mp edgesChecked299]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw299)
private theorem checked299 :
    4 * codeD code299 < (Fintype.card code299.Vertex - 6) * codeC code299 :=
  MostafaFinal.strict_of_compact code299 adj299 witness299 scaled299 2
    adjChecked299.symm bfs299 scores299 margin299

private theorem key299 : MostafaFinal.ScoresOn 3 [[33, 290, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code299 [33, 290, 291, 291] (Eq.refl [33, 290, 291, 291]) (by decide) (by decide +kernel) checked299


private def code300 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 2, 5].get⟩
private def adj300 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 6, 11], [2, 6], [4, 5], [2, 8], [7, 9], [8, 10], [9, 11], [4, 10]]
private def witness300 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled300 : Vector Nat 12 := #v[0, 20, 34, 36, 67, 3, 6, 18, 8, 6, 14, 24]
private theorem bfs300 : bfsCheck 12 (adjData adj300) (witnessData witness300) = true := Eq.refl true
private theorem scores300 : scoresCheck 12 2 (witnessData witness300) scaled300.toList = true := Eq.refl true
private theorem margin300 : marginCheck 12 (adjData adj300) scaled300.toList = true := Eq.refl true
private def vertices300 : Vector code300.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code300.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code300.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code300.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code300.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code300.extra 3))⟩]
private def edges300 : List (code300.Vertex × code300.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code300.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code300.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code300.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code300.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code300.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code300.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code300.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code300.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code300.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code300.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code300.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code300.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code300.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code300.extra 3))⟩, Sum.inl 2)]
private theorem increasing300 : MostafaCompact.increasing (vertices300.toList.map (vertexKey code300)) = true := Eq.refl true
private theorem verticesChecked300 : (letI := codeOrder code300; vertexVector code300.Vertex) = vertices300 :=
  vertexVector_of_increasing code300 vertices300 increasing300
private theorem edgesChecked300 : ((orderedEdges code300) == edges300) = true := Eq.refl true
private theorem adjRaw300 : ((predecessorsFrom code300 vertices300 edges300).toList == adj300.toList) = true := Eq.refl true
private theorem adjChecked300 : (letI := codeOrder code300; indexedPredecessors code300.graph) = adj300 := by
  rw [← predecessorsFrom_eq, verticesChecked300, beq_iff_eq.mp edgesChecked300]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw300)
private theorem checked300 :
    4 * codeD code300 < (Fintype.card code300.Vertex - 6) * codeC code300 :=
  MostafaFinal.strict_of_compact code300 adj300 witness300 scaled300 2
    adjChecked300.symm bfs300 scores300 margin300

private theorem key300 : MostafaFinal.ScoresOn 3 [[34, 288, 290, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code300 [34, 288, 290, 293] (Eq.refl [34, 288, 290, 293]) (by decide) (by decide +kernel) checked300


private def code301 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 3, 4].get⟩
private def adj301 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 8], [1, 4], [2, 3, 7, 11], [2, 6], [5, 7], [4, 6], [2, 9], [8, 10], [9, 11], [4, 10]]
private def witness301 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 2), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled301 : Vector Nat 12 := #v[0, 20, 36, 36, 69, 6, 2, 12, 13, 5, 8, 19]
private theorem bfs301 : bfsCheck 12 (adjData adj301) (witnessData witness301) = true := Eq.refl true
private theorem scores301 : scoresCheck 12 2 (witnessData witness301) scaled301.toList = true := Eq.refl true
private theorem margin301 : marginCheck 12 (adjData adj301) scaled301.toList = true := Eq.refl true
private def vertices301 : Vector code301.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code301.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code301.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code301.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code301.extra 3))⟩]
private def edges301 : List (code301.Vertex × code301.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code301.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code301.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code301.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code301.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code301.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code301.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code301.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code301.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code301.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code301.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code301.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code301.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code301.extra 3))⟩, Sum.inl 2)]
private theorem increasing301 : MostafaCompact.increasing (vertices301.toList.map (vertexKey code301)) = true := Eq.refl true
private theorem verticesChecked301 : (letI := codeOrder code301; vertexVector code301.Vertex) = vertices301 :=
  vertexVector_of_increasing code301 vertices301 increasing301
private theorem edgesChecked301 : ((orderedEdges code301) == edges301) = true := Eq.refl true
private theorem adjRaw301 : ((predecessorsFrom code301 vertices301 edges301).toList == adj301.toList) = true := Eq.refl true
private theorem adjChecked301 : (letI := codeOrder code301; indexedPredecessors code301.graph) = adj301 := by
  rw [← predecessorsFrom_eq, verticesChecked301, beq_iff_eq.mp edgesChecked301]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw301)
private theorem checked301 :
    4 * codeD code301 < (Fintype.card code301.Vertex - 6) * codeC code301 :=
  MostafaFinal.strict_of_compact code301 adj301 witness301 scaled301 2
    adjChecked301.symm bfs301 scores301 margin301

private theorem key301 : MostafaFinal.ScoresOn 3 [[34, 288, 291, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code301 [34, 288, 291, 292] (Eq.refl [34, 288, 291, 292]) (by decide) (by decide +kernel) checked301


private def code302 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 1, 5].get⟩
private def adj302 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 6, 7], [1, 4], [3, 5, 6, 11], [2, 4], [2, 4], [2, 8], [7, 9], [8, 10], [9, 11], [4, 10]]
private def witness302 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(7, 3), (6, 3), (2, 1), (5, 3), (4, 3), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 3), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled302 : Vector Nat 12 := #v[0, 60, 77, 108, 191, 39, 39, 48, 28, 30, 52, 78]
private theorem bfs302 : bfsCheck 12 (adjData adj302) (witnessData witness302) = true := Eq.refl true
private theorem scores302 : scoresCheck 12 6 (witnessData witness302) scaled302.toList = true := Eq.refl true
private theorem margin302 : marginCheck 12 (adjData adj302) scaled302.toList = true := Eq.refl true
private def vertices302 : Vector code302.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code302.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code302.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code302.extra 3))⟩]
private def edges302 : List (code302.Vertex × code302.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code302.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code302.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code302.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code302.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code302.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code302.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code302.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code302.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code302.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code302.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code302.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inl 2)]
private theorem increasing302 : MostafaCompact.increasing (vertices302.toList.map (vertexKey code302)) = true := Eq.refl true
private theorem verticesChecked302 : (letI := codeOrder code302; vertexVector code302.Vertex) = vertices302 :=
  vertexVector_of_increasing code302 vertices302 increasing302
private theorem edgesChecked302 : ((orderedEdges code302) == edges302) = true := Eq.refl true
private theorem adjRaw302 : ((predecessorsFrom code302 vertices302 edges302).toList == adj302.toList) = true := Eq.refl true
private theorem adjChecked302 : (letI := codeOrder code302; indexedPredecessors code302.graph) = adj302 := by
  rw [← predecessorsFrom_eq, verticesChecked302, beq_iff_eq.mp edgesChecked302]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw302)
private theorem checked302 :
    4 * codeD code302 < (Fintype.card code302.Vertex - 6) * codeC code302 :=
  MostafaFinal.strict_of_compact code302 adj302 witness302 scaled302 6
    adjChecked302.symm bfs302 scores302 margin302

private theorem key302 : MostafaFinal.ScoresOn 3 [[34, 289, 289, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code302 [34, 289, 289, 293] (Eq.refl [34, 289, 289, 293]) (by decide) (by decide +kernel) checked302


private def code303 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 2, 4].get⟩
private def adj303 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 6, 8], [1, 4], [3, 5, 7, 11], [2, 4], [2, 7], [4, 6], [2, 9], [8, 10], [9, 11], [4, 10]]
private def witness303 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled303 : Vector Nat 12 := #v[0, 20, 22, 36, 64, 18, 5, 11, 10, 7, 13, 22]
private theorem bfs303 : bfsCheck 12 (adjData adj303) (witnessData witness303) = true := Eq.refl true
private theorem scores303 : scoresCheck 12 2 (witnessData witness303) scaled303.toList = true := Eq.refl true
private theorem margin303 : marginCheck 12 (adjData adj303) scaled303.toList = true := Eq.refl true
private def vertices303 : Vector code303.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code303.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code303.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code303.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code303.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code303.extra 3))⟩]
private def edges303 : List (code303.Vertex × code303.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code303.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code303.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code303.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code303.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code303.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code303.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code303.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code303.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code303.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code303.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code303.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code303.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code303.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code303.extra 3))⟩, Sum.inl 2)]
private theorem increasing303 : MostafaCompact.increasing (vertices303.toList.map (vertexKey code303)) = true := Eq.refl true
private theorem verticesChecked303 : (letI := codeOrder code303; vertexVector code303.Vertex) = vertices303 :=
  vertexVector_of_increasing code303 vertices303 increasing303
private theorem edgesChecked303 : ((orderedEdges code303) == edges303) = true := Eq.refl true
private theorem adjRaw303 : ((predecessorsFrom code303 vertices303 edges303).toList == adj303.toList) = true := Eq.refl true
private theorem adjChecked303 : (letI := codeOrder code303; indexedPredecessors code303.graph) = adj303 := by
  rw [← predecessorsFrom_eq, verticesChecked303, beq_iff_eq.mp edgesChecked303]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw303)
private theorem checked303 :
    4 * codeD code303 < (Fintype.card code303.Vertex - 6) * codeC code303 :=
  MostafaFinal.strict_of_compact code303 adj303 witness303 scaled303 2
    adjChecked303.symm bfs303 scores303 margin303

private theorem key303 : MostafaFinal.ScoresOn 3 [[34, 289, 290, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code303 [34, 289, 290, 292] (Eq.refl [34, 289, 290, 292]) (by decide) (by decide +kernel) checked303


private def code304 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 3, 3].get⟩
private def adj304 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 6, 9], [1, 4], [3, 5, 8, 11], [2, 4], [2, 7], [6, 8], [4, 7], [2, 10], [9, 11], [4, 10]]
private def witness304 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 2), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled304 : Vector Nat 12 := #v[0, 60, 71, 108, 197, 58, 23, 25, 50, 23, 25, 50]
private theorem bfs304 : bfsCheck 12 (adjData adj304) (witnessData witness304) = true := Eq.refl true
private theorem scores304 : scoresCheck 12 6 (witnessData witness304) scaled304.toList = true := Eq.refl true
private theorem margin304 : marginCheck 12 (adjData adj304) scaled304.toList = true := Eq.refl true
private def vertices304 : Vector code304.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code304.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code304.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code304.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code304.extra 3))⟩]
private def edges304 : List (code304.Vertex × code304.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code304.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code304.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code304.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code304.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code304.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code304.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code304.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code304.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code304.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code304.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code304.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code304.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code304.extra 3))⟩, Sum.inl 2)]
private theorem increasing304 : MostafaCompact.increasing (vertices304.toList.map (vertexKey code304)) = true := Eq.refl true
private theorem verticesChecked304 : (letI := codeOrder code304; vertexVector code304.Vertex) = vertices304 :=
  vertexVector_of_increasing code304 vertices304 increasing304
private theorem edgesChecked304 : ((orderedEdges code304) == edges304) = true := Eq.refl true
private theorem adjRaw304 : ((predecessorsFrom code304 vertices304 edges304).toList == adj304.toList) = true := Eq.refl true
private theorem adjChecked304 : (letI := codeOrder code304; indexedPredecessors code304.graph) = adj304 := by
  rw [← predecessorsFrom_eq, verticesChecked304, beq_iff_eq.mp edgesChecked304]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw304)
private theorem checked304 :
    4 * codeD code304 < (Fintype.card code304.Vertex - 6) * codeC code304 :=
  MostafaFinal.strict_of_compact code304 adj304 witness304 scaled304 6
    adjChecked304.symm bfs304 scores304 margin304

private theorem key304 : MostafaFinal.ScoresOn 3 [[34, 289, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code304 [34, 289, 291, 291] (Eq.refl [34, 289, 291, 291]) (by decide) (by decide +kernel) checked304


private def code305 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 2, 2, 3].get⟩
private def adj305 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 9], [1, 4], [3, 6, 8, 11], [2, 6], [4, 5], [2, 8], [4, 7], [2, 10], [9, 11], [4, 10]]
private def witness305 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled305 : Vector Nat 12 := #v[0, 20, 16, 36, 64, 9, 15, 9, 15, 8, 12, 20]
private theorem bfs305 : bfsCheck 12 (adjData adj305) (witnessData witness305) = true := Eq.refl true
private theorem scores305 : scoresCheck 12 2 (witnessData witness305) scaled305.toList = true := Eq.refl true
private theorem margin305 : marginCheck 12 (adjData adj305) scaled305.toList = true := Eq.refl true
private def vertices305 : Vector code305.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code305.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code305.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code305.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code305.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code305.extra 3))⟩]
private def edges305 : List (code305.Vertex × code305.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code305.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code305.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code305.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code305.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code305.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code305.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code305.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code305.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code305.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code305.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code305.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code305.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code305.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code305.extra 3))⟩, Sum.inl 2)]
private theorem increasing305 : MostafaCompact.increasing (vertices305.toList.map (vertexKey code305)) = true := Eq.refl true
private theorem verticesChecked305 : (letI := codeOrder code305; vertexVector code305.Vertex) = vertices305 :=
  vertexVector_of_increasing code305 vertices305 increasing305
private theorem edgesChecked305 : ((orderedEdges code305) == edges305) = true := Eq.refl true
private theorem adjRaw305 : ((predecessorsFrom code305 vertices305 edges305).toList == adj305.toList) = true := Eq.refl true
private theorem adjChecked305 : (letI := codeOrder code305; indexedPredecessors code305.graph) = adj305 := by
  rw [← predecessorsFrom_eq, verticesChecked305, beq_iff_eq.mp edgesChecked305]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw305)
private theorem checked305 :
    4 * codeD code305 < (Fintype.card code305.Vertex - 6) * codeC code305 :=
  MostafaFinal.strict_of_compact code305 adj305 witness305 scaled305 2
    adjChecked305.symm bfs305 scores305 margin305

private theorem key305 : MostafaFinal.ScoresOn 3 [[34, 290, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code305 [34, 290, 290, 291] (Eq.refl [34, 290, 290, 291]) (by decide) (by decide +kernel) checked305


private def code306 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 2, 4].get⟩
private def adj306 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 5, 7, 11], [3, 4], [2, 7], [4, 6], [2, 9], [8, 10], [9, 11], [4, 10]]
private def witness306 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (2, 1), (5, 2), (3, 2), (4, 2), (3, 1), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 2), (4, 1), (2, 1), (3, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled306 : Vector Nat 12 := #v[0, 60, 92, 108, 212, 144, 8, 20, 36, 14, 26, 60]
private theorem bfs306 : bfsCheck 12 (adjData adj306) (witnessData witness306) = true := Eq.refl true
private theorem scores306 : scoresCheck 12 6 (witnessData witness306) scaled306.toList = true := Eq.refl true
private theorem margin306 : marginCheck 12 (adjData adj306) scaled306.toList = true := Eq.refl true
private def vertices306 : Vector code306.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code306.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code306.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code306.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code306.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code306.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code306.extra 3))⟩]
private def edges306 : List (code306.Vertex × code306.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code306.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code306.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code306.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code306.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code306.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code306.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code306.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code306.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code306.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code306.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code306.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code306.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code306.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code306.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code306.extra 3))⟩, Sum.inl 2)]
private theorem increasing306 : MostafaCompact.increasing (vertices306.toList.map (vertexKey code306)) = true := Eq.refl true
private theorem verticesChecked306 : (letI := codeOrder code306; vertexVector code306.Vertex) = vertices306 :=
  vertexVector_of_increasing code306 vertices306 increasing306
private theorem edgesChecked306 : ((orderedEdges code306) == edges306) = true := Eq.refl true
private theorem adjRaw306 : ((predecessorsFrom code306 vertices306 edges306).toList == adj306.toList) = true := Eq.refl true
private theorem adjChecked306 : (letI := codeOrder code306; indexedPredecessors code306.graph) = adj306 := by
  rw [← predecessorsFrom_eq, verticesChecked306, beq_iff_eq.mp edgesChecked306]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw306)
private theorem checked306 :
    4 * codeD code306 < (Fintype.card code306.Vertex - 6) * codeC code306 :=
  MostafaFinal.strict_of_compact code306 adj306 witness306 scaled306 6
    adjChecked306.symm bfs306 scores306 margin306

private theorem key306 : MostafaFinal.ScoresOn 3 [[35, 288, 290, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code306 [35, 288, 290, 292] (Eq.refl [35, 288, 290, 292]) (by decide) (by decide +kernel) checked306


private def code307 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 3, 3].get⟩
private def adj307 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 9], [1, 5], [2, 5, 8, 11], [3, 4], [2, 7], [6, 8], [4, 7], [2, 10], [9, 11], [4, 10]]
private def witness307 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled307 : Vector Nat 12 := #v[0, 20, 31, 36, 71, 48, 5, 2, 13, 5, 2, 13]
private theorem bfs307 : bfsCheck 12 (adjData adj307) (witnessData witness307) = true := Eq.refl true
private theorem scores307 : scoresCheck 12 2 (witnessData witness307) scaled307.toList = true := Eq.refl true
private theorem margin307 : marginCheck 12 (adjData adj307) scaled307.toList = true := Eq.refl true
private def vertices307 : Vector code307.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code307.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code307.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code307.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code307.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code307.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code307.extra 3))⟩]
private def edges307 : List (code307.Vertex × code307.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code307.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code307.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code307.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code307.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code307.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code307.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code307.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code307.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code307.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code307.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code307.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code307.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code307.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code307.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code307.extra 3))⟩, Sum.inl 2)]
private theorem increasing307 : MostafaCompact.increasing (vertices307.toList.map (vertexKey code307)) = true := Eq.refl true
private theorem verticesChecked307 : (letI := codeOrder code307; vertexVector code307.Vertex) = vertices307 :=
  vertexVector_of_increasing code307 vertices307 increasing307
private theorem edgesChecked307 : ((orderedEdges code307) == edges307) = true := Eq.refl true
private theorem adjRaw307 : ((predecessorsFrom code307 vertices307 edges307).toList == adj307.toList) = true := Eq.refl true
private theorem adjChecked307 : (letI := codeOrder code307; indexedPredecessors code307.graph) = adj307 := by
  rw [← predecessorsFrom_eq, verticesChecked307, beq_iff_eq.mp edgesChecked307]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw307)
private theorem checked307 :
    4 * codeD code307 < (Fintype.card code307.Vertex - 6) * codeC code307 :=
  MostafaFinal.strict_of_compact code307 adj307 witness307 scaled307 2
    adjChecked307.symm bfs307 scores307 margin307

private theorem key307 : MostafaFinal.ScoresOn 3 [[35, 288, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code307 [35, 288, 291, 291] (Eq.refl [35, 288, 291, 291]) (by decide) (by decide +kernel) checked307


private def code308 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 1, 1, 4].get⟩
private def adj308 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 8], [1, 6], [5, 6, 7, 11], [2, 4], [3, 4], [2, 4], [2, 9], [8, 10], [9, 11], [4, 10]]
private def witness308 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (4, 1), (5, 1), (3, 1), (5, 1), (7, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (3, 2), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled308 : Vector Nat 12 := #v[0, 20, 19, 36, 67, 11, 48, 11, 8, 6, 14, 24]
private theorem bfs308 : bfsCheck 12 (adjData adj308) (witnessData witness308) = true := Eq.refl true
private theorem scores308 : scoresCheck 12 2 (witnessData witness308) scaled308.toList = true := Eq.refl true
private theorem margin308 : marginCheck 12 (adjData adj308) scaled308.toList = true := Eq.refl true
private def vertices308 : Vector code308.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code308.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code308.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code308.extra 3))⟩]
private def edges308 : List (code308.Vertex × code308.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code308.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code308.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code308.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code308.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code308.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code308.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code308.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code308.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code308.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code308.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code308.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inl 2)]
private theorem increasing308 : MostafaCompact.increasing (vertices308.toList.map (vertexKey code308)) = true := Eq.refl true
private theorem verticesChecked308 : (letI := codeOrder code308; vertexVector code308.Vertex) = vertices308 :=
  vertexVector_of_increasing code308 vertices308 increasing308
private theorem edgesChecked308 : ((orderedEdges code308) == edges308) = true := Eq.refl true
private theorem adjRaw308 : ((predecessorsFrom code308 vertices308 edges308).toList == adj308.toList) = true := Eq.refl true
private theorem adjChecked308 : (letI := codeOrder code308; indexedPredecessors code308.graph) = adj308 := by
  rw [← predecessorsFrom_eq, verticesChecked308, beq_iff_eq.mp edgesChecked308]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw308)
private theorem checked308 :
    4 * codeD code308 < (Fintype.card code308.Vertex - 6) * codeC code308 :=
  MostafaFinal.strict_of_compact code308 adj308 witness308 scaled308 2
    adjChecked308.symm bfs308 scores308 margin308

private theorem key308 : MostafaFinal.ScoresOn 3 [[35, 289, 289, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code308 [35, 289, 289, 292] (Eq.refl [35, 289, 289, 292]) (by decide) (by decide +kernel) checked308


private def code309 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 1, 2, 3].get⟩
private def adj309 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 6, 8, 11], [2, 4], [3, 4], [2, 8], [4, 7], [2, 10], [9, 11], [4, 10]]
private def witness309 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (3, 2), (2, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled309 : Vector Nat 12 := #v[0, 20, 16, 36, 68, 16, 48, 4, 12, 6, 8, 18]
private theorem bfs309 : bfsCheck 12 (adjData adj309) (witnessData witness309) = true := Eq.refl true
private theorem scores309 : scoresCheck 12 2 (witnessData witness309) scaled309.toList = true := Eq.refl true
private theorem margin309 : marginCheck 12 (adjData adj309) scaled309.toList = true := Eq.refl true
private def vertices309 : Vector code309.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code309.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code309.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code309.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code309.extra 3))⟩]
private def edges309 : List (code309.Vertex × code309.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code309.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code309.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code309.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code309.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code309.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code309.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code309.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code309.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code309.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code309.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code309.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code309.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code309.extra 3))⟩, Sum.inl 2)]
private theorem increasing309 : MostafaCompact.increasing (vertices309.toList.map (vertexKey code309)) = true := Eq.refl true
private theorem verticesChecked309 : (letI := codeOrder code309; vertexVector code309.Vertex) = vertices309 :=
  vertexVector_of_increasing code309 vertices309 increasing309
private theorem edgesChecked309 : ((orderedEdges code309) == edges309) = true := Eq.refl true
private theorem adjRaw309 : ((predecessorsFrom code309 vertices309 edges309).toList == adj309.toList) = true := Eq.refl true
private theorem adjChecked309 : (letI := codeOrder code309; indexedPredecessors code309.graph) = adj309 := by
  rw [← predecessorsFrom_eq, verticesChecked309, beq_iff_eq.mp edgesChecked309]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw309)
private theorem checked309 :
    4 * codeD code309 < (Fintype.card code309.Vertex - 6) * codeC code309 :=
  MostafaFinal.strict_of_compact code309 adj309 witness309 scaled309 2
    adjChecked309.symm bfs309 scores309 margin309

private theorem key309 : MostafaFinal.ScoresOn 3 [[35, 289, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code309 [35, 289, 290, 291] (Eq.refl [35, 289, 290, 291]) (by decide) (by decide +kernel) checked309


private def code310 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 2, 2, 2].get⟩
private def adj310 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [6, 7, 9, 11], [2, 6], [4, 5], [3, 4], [2, 9], [4, 8], [2, 11], [4, 10]]
private def witness310 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (7, 3), (2, 1), (4, 1), (6, 1), (5, 1), (3, 1), (6, 1), (5, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (6, 3), (1, 1), (3, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(7, 3), (6, 3), (0, 1), (5, 3), (3, 3), (1, 1), (2, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 3), (0, 1), (2, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 3), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (4, 3), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled310 : Vector Nat 12 := #v[0, 60, 36, 108, 204, 22, 46, 144, 22, 46, 22, 46]
private theorem bfs310 : bfsCheck 12 (adjData adj310) (witnessData witness310) = true := Eq.refl true
private theorem scores310 : scoresCheck 12 6 (witnessData witness310) scaled310.toList = true := Eq.refl true
private theorem margin310 : marginCheck 12 (adjData adj310) scaled310.toList = true := Eq.refl true
private def vertices310 : Vector code310.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code310.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code310.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code310.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code310.extra 3))⟩]
private def edges310 : List (code310.Vertex × code310.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code310.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code310.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code310.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code310.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code310.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code310.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code310.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code310.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code310.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code310.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code310.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code310.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code310.extra 3))⟩, Sum.inl 2)]
private theorem increasing310 : MostafaCompact.increasing (vertices310.toList.map (vertexKey code310)) = true := Eq.refl true
private theorem verticesChecked310 : (letI := codeOrder code310; vertexVector code310.Vertex) = vertices310 :=
  vertexVector_of_increasing code310 vertices310 increasing310
private theorem edgesChecked310 : ((orderedEdges code310) == edges310) = true := Eq.refl true
private theorem adjRaw310 : ((predecessorsFrom code310 vertices310 edges310).toList == adj310.toList) = true := Eq.refl true
private theorem adjChecked310 : (letI := codeOrder code310; indexedPredecessors code310.graph) = adj310 := by
  rw [← predecessorsFrom_eq, verticesChecked310, beq_iff_eq.mp edgesChecked310]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw310)
private theorem checked310 :
    4 * codeD code310 < (Fintype.card code310.Vertex - 6) * codeC code310 :=
  MostafaFinal.strict_of_compact code310 adj310 witness310 scaled310 6
    adjChecked310.symm bfs310 scores310 margin310

private theorem key310 : MostafaFinal.ScoresOn 3 [[35, 290, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code310 [35, 290, 290, 290] (Eq.refl [35, 290, 290, 290]) (by decide) (by decide +kernel) checked310


private def code311 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 0, 2, 3].get⟩
private def adj311 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 9], [1, 5], [2, 7, 8, 11], [3, 8], [2, 7], [4, 6], [4, 5], [2, 10], [9, 11], [4, 10]]
private def witness311 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled311 : Vector Nat 12 := #v[0, 20, 25, 36, 70, 48, 2, 7, 56, 4, 2, 14]
private theorem bfs311 : bfsCheck 12 (adjData adj311) (witnessData witness311) = true := Eq.refl true
private theorem scores311 : scoresCheck 12 2 (witnessData witness311) scaled311.toList = true := Eq.refl true
private theorem margin311 : marginCheck 12 (adjData adj311) scaled311.toList = true := Eq.refl true
private def vertices311 : Vector code311.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code311.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code311.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code311.extra 3))⟩]
private def edges311 : List (code311.Vertex × code311.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code311.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code311.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code311.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code311.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code311.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code311.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code311.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code311.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code311.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code311.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code311.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code311.extra 3))⟩, Sum.inl 2)]
private theorem increasing311 : MostafaCompact.increasing (vertices311.toList.map (vertexKey code311)) = true := Eq.refl true
private theorem verticesChecked311 : (letI := codeOrder code311; vertexVector code311.Vertex) = vertices311 :=
  vertexVector_of_increasing code311 vertices311 increasing311
private theorem edgesChecked311 : ((orderedEdges code311) == edges311) = true := Eq.refl true
private theorem adjRaw311 : ((predecessorsFrom code311 vertices311 edges311).toList == adj311.toList) = true := Eq.refl true
private theorem adjChecked311 : (letI := codeOrder code311; indexedPredecessors code311.graph) = adj311 := by
  rw [← predecessorsFrom_eq, verticesChecked311, beq_iff_eq.mp edgesChecked311]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw311)
private theorem checked311 :
    4 * codeD code311 < (Fintype.card code311.Vertex - 6) * codeC code311 :=
  MostafaFinal.strict_of_compact code311 adj311 witness311 scaled311 2
    adjChecked311.symm bfs311 scores311 margin311

private theorem key311 : MostafaFinal.ScoresOn 3 [[36, 288, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code311 [36, 288, 290, 291] (Eq.refl [36, 288, 290, 291]) (by decide) (by decide +kernel) checked311


private def code312 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 1, 1, 3].get⟩
private def adj312 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 8, 11], [2, 4], [3, 8], [2, 4], [4, 6], [2, 10], [9, 11], [4, 10]]
private def witness312 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (8, 3), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (7, 3), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (0, 1), (5, 2), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (6, 3), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (5, 3), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(8, 3), (7, 3), (1, 1), (6, 3), (3, 3), (2, 1), (5, 3), (2, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (4, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 3), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled312 : Vector Nat 12 := #v[0, 60, 45, 108, 205, 32, 144, 32, 168, 14, 20, 54]
private theorem bfs312 : bfsCheck 12 (adjData adj312) (witnessData witness312) = true := Eq.refl true
private theorem scores312 : scoresCheck 12 6 (witnessData witness312) scaled312.toList = true := Eq.refl true
private theorem margin312 : marginCheck 12 (adjData adj312) scaled312.toList = true := Eq.refl true
private def vertices312 : Vector code312.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code312.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code312.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code312.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code312.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code312.extra 3))⟩]
private def edges312 : List (code312.Vertex × code312.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code312.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code312.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code312.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code312.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code312.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code312.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code312.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code312.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code312.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code312.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code312.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code312.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code312.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code312.extra 3))⟩, Sum.inl 2)]
private theorem increasing312 : MostafaCompact.increasing (vertices312.toList.map (vertexKey code312)) = true := Eq.refl true
private theorem verticesChecked312 : (letI := codeOrder code312; vertexVector code312.Vertex) = vertices312 :=
  vertexVector_of_increasing code312 vertices312 increasing312
private theorem edgesChecked312 : ((orderedEdges code312) == edges312) = true := Eq.refl true
private theorem adjRaw312 : ((predecessorsFrom code312 vertices312 edges312).toList == adj312.toList) = true := Eq.refl true
private theorem adjChecked312 : (letI := codeOrder code312; indexedPredecessors code312.graph) = adj312 := by
  rw [← predecessorsFrom_eq, verticesChecked312, beq_iff_eq.mp edgesChecked312]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw312)
private theorem checked312 :
    4 * codeD code312 < (Fintype.card code312.Vertex - 6) * codeC code312 :=
  MostafaFinal.strict_of_compact code312 adj312 witness312 scaled312 6
    adjChecked312.symm bfs312 scores312 margin312

private theorem key312 : MostafaFinal.ScoresOn 3 [[36, 289, 289, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code312 [36, 289, 289, 291] (Eq.refl [36, 289, 289, 291]) (by decide) (by decide +kernel) checked312


private def code313 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 1, 2, 2].get⟩
private def adj313 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 10], [1, 6], [5, 8, 9, 11], [2, 4], [3, 9], [2, 8], [4, 7], [4, 6], [2, 11], [4, 10]]
private def witness313 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled313 : Vector Nat 12 := #v[0, 20, 8, 36, 68, 12, 48, 3, 13, 56, 3, 13]
private theorem bfs313 : bfsCheck 12 (adjData adj313) (witnessData witness313) = true := Eq.refl true
private theorem scores313 : scoresCheck 12 2 (witnessData witness313) scaled313.toList = true := Eq.refl true
private theorem margin313 : marginCheck 12 (adjData adj313) scaled313.toList = true := Eq.refl true
private def vertices313 : Vector code313.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code313.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code313.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code313.extra 3))⟩]
private def edges313 : List (code313.Vertex × code313.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code313.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code313.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code313.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code313.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code313.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code313.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code313.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code313.extra 3))⟩, Sum.inl 2)]
private theorem increasing313 : MostafaCompact.increasing (vertices313.toList.map (vertexKey code313)) = true := Eq.refl true
private theorem verticesChecked313 : (letI := codeOrder code313; vertexVector code313.Vertex) = vertices313 :=
  vertexVector_of_increasing code313 vertices313 increasing313
private theorem edgesChecked313 : ((orderedEdges code313) == edges313) = true := Eq.refl true
private theorem adjRaw313 : ((predecessorsFrom code313 vertices313 edges313).toList == adj313.toList) = true := Eq.refl true
private theorem adjChecked313 : (letI := codeOrder code313; indexedPredecessors code313.graph) = adj313 := by
  rw [← predecessorsFrom_eq, verticesChecked313, beq_iff_eq.mp edgesChecked313]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw313)
private theorem checked313 :
    4 * codeD code313 < (Fintype.card code313.Vertex - 6) * codeC code313 :=
  MostafaFinal.strict_of_compact code313 adj313 witness313 scaled313 2
    adjChecked313.symm bfs313 scores313 margin313

private theorem key313 : MostafaFinal.ScoresOn 3 [[36, 289, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code313 [36, 289, 290, 290] (Eq.refl [36, 289, 290, 290]) (by decide) (by decide +kernel) checked313

def keys : List (List ℕ) := [[33, 290, 290, 292],
  [33, 290, 291, 291],
  [34, 288, 290, 293],
  [34, 288, 291, 292],
  [34, 289, 289, 293],
  [34, 289, 290, 292],
  [34, 289, 291, 291],
  [34, 290, 290, 291],
  [35, 288, 290, 292],
  [35, 288, 291, 291],
  [35, 289, 289, 292],
  [35, 289, 290, 291],
  [35, 290, 290, 290],
  [36, 288, 290, 291],
  [36, 289, 289, 291],
  [36, 289, 290, 290]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key298, MostafaFinal.scoresOn_append.mpr
        ⟨key299, MostafaFinal.scoresOn_append.mpr
          ⟨key300, MostafaFinal.scoresOn_append.mpr
            ⟨key301, MostafaFinal.scoresOn_append.mpr
              ⟨key302, MostafaFinal.scoresOn_append.mpr
                ⟨key303, MostafaFinal.scoresOn_append.mpr
                  ⟨key304, MostafaFinal.scoresOn_append.mpr
                    ⟨key305, MostafaFinal.scoresOn_append.mpr
                      ⟨key306, MostafaFinal.scoresOn_append.mpr
                        ⟨key307, MostafaFinal.scoresOn_append.mpr
                          ⟨key308, MostafaFinal.scoresOn_append.mpr
                            ⟨key309, MostafaFinal.scoresOn_append.mpr
                              ⟨key310, MostafaFinal.scoresOn_append.mpr
                                ⟨key311, MostafaFinal.scoresOn_append.mpr
                                  ⟨key312, key313⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At298N16
