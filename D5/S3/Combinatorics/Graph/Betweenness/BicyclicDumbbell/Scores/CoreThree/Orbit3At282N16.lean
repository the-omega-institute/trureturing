/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At282N16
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
namespace Orbit3At282N16

private def code282 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 2, 7].get⟩
private def adj282 : Vector (List (Fin 12)) 12 := #v[[2], [2, 3, 5], [0, 1, 4, 11], [1, 4], [2, 3], [1, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness282 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled282 : Vector Nat 12 := #v[0, 37, 50, 4, 5, 26, 20, 14, 12, 16, 22, 28]
private theorem bfs282 : bfsCheck 12 (adjData adj282) (witnessData witness282) = true := Eq.refl true
private theorem scores282 : scoresCheck 12 2 (witnessData witness282) scaled282.toList = true := Eq.refl true
private theorem margin282 : marginCheck 12 (adjData adj282) scaled282.toList = true := Eq.refl true
private def vertices282 : Vector code282.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code282.extra 3))⟩]
private def edges282 : List (code282.Vertex × code282.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code282.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code282.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code282.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code282.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code282.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code282.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code282.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code282.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code282.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inl 2)]
private theorem increasing282 : MostafaCompact.increasing (vertices282.toList.map (vertexKey code282)) = true := Eq.refl true
private theorem verticesChecked282 : (letI := codeOrder code282; vertexVector code282.Vertex) = vertices282 :=
  vertexVector_of_increasing code282 vertices282 increasing282
private theorem edgesChecked282 : ((orderedEdges code282) == edges282) = true := Eq.refl true
private theorem adjRaw282 : ((predecessorsFrom code282 vertices282 edges282).toList == adj282.toList) = true := Eq.refl true
private theorem adjChecked282 : (letI := codeOrder code282; indexedPredecessors code282.graph) = adj282 := by
  rw [← predecessorsFrom_eq, verticesChecked282, beq_iff_eq.mp edgesChecked282]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw282)
private theorem checked282 :
    4 * codeD code282 < (Fintype.card code282.Vertex - 6) * codeC code282 :=
  MostafaFinal.strict_of_compact code282 adj282 witness282 scaled282 2
    adjChecked282.symm bfs282 scores282 margin282

private theorem key282 : MostafaFinal.ScoresOn 3 [[32, 288, 290, 295]] :=
  MostafaFinal.scoresOn_singleton_of_serial code282 [32, 288, 290, 295] (Eq.refl [32, 288, 290, 295]) (by decide) (by decide +kernel) checked282


private def code283 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 3, 6].get⟩
private def adj283 : Vector (List (Fin 12)) 12 := #v[[2], [2, 3, 6], [0, 1, 5, 11], [1, 4], [3, 5], [2, 4], [1, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness283 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (3, 1), (4, 2), (4, 1), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 2), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled283 : Vector Nat 12 := #v[0, 41, 54, 8, 2, 10, 24, 16, 10, 11, 18, 26]
private theorem bfs283 : bfsCheck 12 (adjData adj283) (witnessData witness283) = true := Eq.refl true
private theorem scores283 : scoresCheck 12 2 (witnessData witness283) scaled283.toList = true := Eq.refl true
private theorem margin283 : marginCheck 12 (adjData adj283) scaled283.toList = true := Eq.refl true
private def vertices283 : Vector code283.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code283.extra 3))⟩]
private def edges283 : List (code283.Vertex × code283.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code283.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code283.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code283.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code283.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code283.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code283.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code283.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code283.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code283.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inl 2)]
private theorem increasing283 : MostafaCompact.increasing (vertices283.toList.map (vertexKey code283)) = true := Eq.refl true
private theorem verticesChecked283 : (letI := codeOrder code283; vertexVector code283.Vertex) = vertices283 :=
  vertexVector_of_increasing code283 vertices283 increasing283
private theorem edgesChecked283 : ((orderedEdges code283) == edges283) = true := Eq.refl true
private theorem adjRaw283 : ((predecessorsFrom code283 vertices283 edges283).toList == adj283.toList) = true := Eq.refl true
private theorem adjChecked283 : (letI := codeOrder code283; indexedPredecessors code283.graph) = adj283 := by
  rw [← predecessorsFrom_eq, verticesChecked283, beq_iff_eq.mp edgesChecked283]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw283)
private theorem checked283 :
    4 * codeD code283 < (Fintype.card code283.Vertex - 6) * codeC code283 :=
  MostafaFinal.strict_of_compact code283 adj283 witness283 scaled283 2
    adjChecked283.symm bfs283 scores283 margin283

private theorem key283 : MostafaFinal.ScoresOn 3 [[32, 288, 291, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code283 [32, 288, 291, 294] (Eq.refl [32, 288, 291, 294]) (by decide) (by decide +kernel) checked283


private def code284 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 4, 5].get⟩
private def adj284 : Vector (List (Fin 12)) 12 := #v[[2], [2, 3, 7], [0, 1, 6, 11], [1, 4], [3, 5], [4, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness284 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled284 : Vector Nat 12 := #v[0, 43, 56, 15, 6, 7, 17, 20, 10, 6, 12, 22]
private theorem bfs284 : bfsCheck 12 (adjData adj284) (witnessData witness284) = true := Eq.refl true
private theorem scores284 : scoresCheck 12 2 (witnessData witness284) scaled284.toList = true := Eq.refl true
private theorem margin284 : marginCheck 12 (adjData adj284) scaled284.toList = true := Eq.refl true
private def vertices284 : Vector code284.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code284.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code284.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code284.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code284.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code284.extra 3))⟩]
private def edges284 : List (code284.Vertex × code284.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code284.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code284.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code284.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code284.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code284.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code284.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code284.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code284.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code284.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code284.extra 3))⟩, Sum.inl 2)]
private theorem increasing284 : MostafaCompact.increasing (vertices284.toList.map (vertexKey code284)) = true := Eq.refl true
private theorem verticesChecked284 : (letI := codeOrder code284; vertexVector code284.Vertex) = vertices284 :=
  vertexVector_of_increasing code284 vertices284 increasing284
private theorem edgesChecked284 : ((orderedEdges code284) == edges284) = true := Eq.refl true
private theorem adjRaw284 : ((predecessorsFrom code284 vertices284 edges284).toList == adj284.toList) = true := Eq.refl true
private theorem adjChecked284 : (letI := codeOrder code284; indexedPredecessors code284.graph) = adj284 := by
  rw [← predecessorsFrom_eq, verticesChecked284, beq_iff_eq.mp edgesChecked284]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw284)
private theorem checked284 :
    4 * codeD code284 < (Fintype.card code284.Vertex - 6) * codeC code284 :=
  MostafaFinal.strict_of_compact code284 adj284 witness284 scaled284 2
    adjChecked284.symm bfs284 scores284 margin284

private theorem key284 : MostafaFinal.ScoresOn 3 [[32, 288, 292, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code284 [32, 288, 292, 293] (Eq.refl [32, 288, 292, 293]) (by decide) (by decide +kernel) checked284


private def code285 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 1, 7].get⟩
private def adj285 : Vector (List (Fin 12)) 12 := #v[[2], [3, 4, 5], [0, 3, 4, 11], [1, 2], [1, 2], [1, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness285 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(6, 3), (3, 1), (5, 3), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled285 : Vector Nat 12 := #v[0, 91, 135, 37, 37, 74, 60, 48, 46, 56, 70, 84]
private theorem bfs285 : bfsCheck 12 (adjData adj285) (witnessData witness285) = true := Eq.refl true
private theorem scores285 : scoresCheck 12 6 (witnessData witness285) scaled285.toList = true := Eq.refl true
private theorem margin285 : marginCheck 12 (adjData adj285) scaled285.toList = true := Eq.refl true
private def vertices285 : Vector code285.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code285.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code285.extra 3))⟩]
private def edges285 : List (code285.Vertex × code285.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code285.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code285.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code285.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code285.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code285.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code285.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code285.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code285.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code285.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code285.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inl 2)]
private theorem increasing285 : MostafaCompact.increasing (vertices285.toList.map (vertexKey code285)) = true := Eq.refl true
private theorem verticesChecked285 : (letI := codeOrder code285; vertexVector code285.Vertex) = vertices285 :=
  vertexVector_of_increasing code285 vertices285 increasing285
private theorem edgesChecked285 : ((orderedEdges code285) == edges285) = true := Eq.refl true
private theorem adjRaw285 : ((predecessorsFrom code285 vertices285 edges285).toList == adj285.toList) = true := Eq.refl true
private theorem adjChecked285 : (letI := codeOrder code285; indexedPredecessors code285.graph) = adj285 := by
  rw [← predecessorsFrom_eq, verticesChecked285, beq_iff_eq.mp edgesChecked285]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw285)
private theorem checked285 :
    4 * codeD code285 < (Fintype.card code285.Vertex - 6) * codeC code285 :=
  MostafaFinal.strict_of_compact code285 adj285 witness285 scaled285 6
    adjChecked285.symm bfs285 scores285 margin285

private theorem key285 : MostafaFinal.ScoresOn 3 [[32, 289, 289, 295]] :=
  MostafaFinal.scoresOn_singleton_of_serial code285 [32, 289, 289, 295] (Eq.refl [32, 289, 289, 295]) (by decide) (by decide +kernel) checked285


private def code286 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 2, 6].get⟩
private def adj286 : Vector (List (Fin 12)) 12 := #v[[2], [3, 4, 6], [0, 3, 5, 11], [1, 2], [1, 5], [2, 4], [1, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness286 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled286 : Vector Nat 12 := #v[0, 30, 46, 18, 7, 9, 22, 16, 13, 15, 20, 26]
private theorem bfs286 : bfsCheck 12 (adjData adj286) (witnessData witness286) = true := Eq.refl true
private theorem scores286 : scoresCheck 12 2 (witnessData witness286) scaled286.toList = true := Eq.refl true
private theorem margin286 : marginCheck 12 (adjData adj286) scaled286.toList = true := Eq.refl true
private def vertices286 : Vector code286.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code286.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code286.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code286.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code286.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code286.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code286.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code286.extra 3))⟩]
private def edges286 : List (code286.Vertex × code286.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code286.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code286.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code286.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code286.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code286.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code286.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code286.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code286.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code286.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code286.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code286.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code286.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code286.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code286.extra 3))⟩, Sum.inl 2)]
private theorem increasing286 : MostafaCompact.increasing (vertices286.toList.map (vertexKey code286)) = true := Eq.refl true
private theorem verticesChecked286 : (letI := codeOrder code286; vertexVector code286.Vertex) = vertices286 :=
  vertexVector_of_increasing code286 vertices286 increasing286
private theorem edgesChecked286 : ((orderedEdges code286) == edges286) = true := Eq.refl true
private theorem adjRaw286 : ((predecessorsFrom code286 vertices286 edges286).toList == adj286.toList) = true := Eq.refl true
private theorem adjChecked286 : (letI := codeOrder code286; indexedPredecessors code286.graph) = adj286 := by
  rw [← predecessorsFrom_eq, verticesChecked286, beq_iff_eq.mp edgesChecked286]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw286)
private theorem checked286 :
    4 * codeD code286 < (Fintype.card code286.Vertex - 6) * codeC code286 :=
  MostafaFinal.strict_of_compact code286 adj286 witness286 scaled286 2
    adjChecked286.symm bfs286 scores286 margin286

private theorem key286 : MostafaFinal.ScoresOn 3 [[32, 289, 290, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code286 [32, 289, 290, 294] (Eq.refl [32, 289, 290, 294]) (by decide) (by decide +kernel) checked286


private def code287 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 3, 5].get⟩
private def adj287 : Vector (List (Fin 12)) 12 := #v[[2], [3, 4, 7], [0, 3, 6, 11], [1, 2], [1, 5], [4, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness287 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 1), (5, 3), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled287 : Vector Nat 12 := #v[0, 101, 149, 61, 32, 25, 41, 57, 38, 34, 47, 69]
private theorem bfs287 : bfsCheck 12 (adjData adj287) (witnessData witness287) = true := Eq.refl true
private theorem scores287 : scoresCheck 12 6 (witnessData witness287) scaled287.toList = true := Eq.refl true
private theorem margin287 : marginCheck 12 (adjData adj287) scaled287.toList = true := Eq.refl true
private def vertices287 : Vector code287.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code287.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code287.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code287.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code287.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code287.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code287.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code287.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code287.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code287.extra 3))⟩]
private def edges287 : List (code287.Vertex × code287.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code287.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code287.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code287.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code287.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code287.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code287.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code287.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code287.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code287.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code287.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code287.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code287.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code287.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code287.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code287.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code287.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code287.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code287.extra 3))⟩, Sum.inl 2)]
private theorem increasing287 : MostafaCompact.increasing (vertices287.toList.map (vertexKey code287)) = true := Eq.refl true
private theorem verticesChecked287 : (letI := codeOrder code287; vertexVector code287.Vertex) = vertices287 :=
  vertexVector_of_increasing code287 vertices287 increasing287
private theorem edgesChecked287 : ((orderedEdges code287) == edges287) = true := Eq.refl true
private theorem adjRaw287 : ((predecessorsFrom code287 vertices287 edges287).toList == adj287.toList) = true := Eq.refl true
private theorem adjChecked287 : (letI := codeOrder code287; indexedPredecessors code287.graph) = adj287 := by
  rw [← predecessorsFrom_eq, verticesChecked287, beq_iff_eq.mp edgesChecked287]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw287)
private theorem checked287 :
    4 * codeD code287 < (Fintype.card code287.Vertex - 6) * codeC code287 :=
  MostafaFinal.strict_of_compact code287 adj287 witness287 scaled287 6
    adjChecked287.symm bfs287 scores287 margin287

private theorem key287 : MostafaFinal.ScoresOn 3 [[32, 289, 291, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code287 [32, 289, 291, 293] (Eq.refl [32, 289, 291, 293]) (by decide) (by decide +kernel) checked287


private def code288 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 4, 4].get⟩
private def adj288 : Vector (List (Fin 12)) 12 := #v[[2], [3, 4, 8], [0, 3, 7, 11], [1, 2], [1, 5], [4, 6], [5, 7], [2, 6], [1, 9], [8, 10], [9, 11], [2, 10]]
private def witness288 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled288 : Vector Nat 12 := #v[0, 34, 50, 20, 14, 9, 11, 18, 14, 9, 11, 18]
private theorem bfs288 : bfsCheck 12 (adjData adj288) (witnessData witness288) = true := Eq.refl true
private theorem scores288 : scoresCheck 12 2 (witnessData witness288) scaled288.toList = true := Eq.refl true
private theorem margin288 : marginCheck 12 (adjData adj288) scaled288.toList = true := Eq.refl true
private def vertices288 : Vector code288.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code288.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code288.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code288.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code288.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code288.extra 3))⟩]
private def edges288 : List (code288.Vertex × code288.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code288.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code288.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code288.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code288.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code288.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code288.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code288.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code288.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code288.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code288.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code288.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code288.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code288.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code288.extra 3))⟩, Sum.inl 2)]
private theorem increasing288 : MostafaCompact.increasing (vertices288.toList.map (vertexKey code288)) = true := Eq.refl true
private theorem verticesChecked288 : (letI := codeOrder code288; vertexVector code288.Vertex) = vertices288 :=
  vertexVector_of_increasing code288 vertices288 increasing288
private theorem edgesChecked288 : ((orderedEdges code288) == edges288) = true := Eq.refl true
private theorem adjRaw288 : ((predecessorsFrom code288 vertices288 edges288).toList == adj288.toList) = true := Eq.refl true
private theorem adjChecked288 : (letI := codeOrder code288; indexedPredecessors code288.graph) = adj288 := by
  rw [← predecessorsFrom_eq, verticesChecked288, beq_iff_eq.mp edgesChecked288]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw288)
private theorem checked288 :
    4 * codeD code288 < (Fintype.card code288.Vertex - 6) * codeC code288 :=
  MostafaFinal.strict_of_compact code288 adj288 witness288 scaled288 2
    adjChecked288.symm bfs288 scores288 margin288

private theorem key288 : MostafaFinal.ScoresOn 3 [[32, 289, 292, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code288 [32, 289, 292, 292] (Eq.refl [32, 289, 292, 292]) (by decide) (by decide +kernel) checked288


private def code289 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 2, 2, 5].get⟩
private def adj289 : Vector (List (Fin 12)) 12 := #v[[2], [3, 5, 7], [0, 4, 6, 11], [1, 4], [2, 3], [1, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness289 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled289 : Vector Nat 12 := #v[0, 28, 46, 12, 14, 12, 14, 18, 14, 14, 18, 24]
private theorem bfs289 : bfsCheck 12 (adjData adj289) (witnessData witness289) = true := Eq.refl true
private theorem scores289 : scoresCheck 12 2 (witnessData witness289) scaled289.toList = true := Eq.refl true
private theorem margin289 : marginCheck 12 (adjData adj289) scaled289.toList = true := Eq.refl true
private def vertices289 : Vector code289.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code289.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code289.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code289.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code289.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code289.extra 3))⟩]
private def edges289 : List (code289.Vertex × code289.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code289.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code289.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code289.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code289.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code289.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code289.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code289.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code289.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code289.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code289.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code289.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code289.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code289.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inl 2)]
private theorem increasing289 : MostafaCompact.increasing (vertices289.toList.map (vertexKey code289)) = true := Eq.refl true
private theorem verticesChecked289 : (letI := codeOrder code289; vertexVector code289.Vertex) = vertices289 :=
  vertexVector_of_increasing code289 vertices289 increasing289
private theorem edgesChecked289 : ((orderedEdges code289) == edges289) = true := Eq.refl true
private theorem adjRaw289 : ((predecessorsFrom code289 vertices289 edges289).toList == adj289.toList) = true := Eq.refl true
private theorem adjChecked289 : (letI := codeOrder code289; indexedPredecessors code289.graph) = adj289 := by
  rw [← predecessorsFrom_eq, verticesChecked289, beq_iff_eq.mp edgesChecked289]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw289)
private theorem checked289 :
    4 * codeD code289 < (Fintype.card code289.Vertex - 6) * codeC code289 :=
  MostafaFinal.strict_of_compact code289 adj289 witness289 scaled289 2
    adjChecked289.symm bfs289 scores289 margin289

private theorem key289 : MostafaFinal.ScoresOn 3 [[32, 290, 290, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code289 [32, 290, 290, 293] (Eq.refl [32, 290, 290, 293]) (by decide) (by decide +kernel) checked289


private def code290 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 2, 3, 4].get⟩
private def adj290 : Vector (List (Fin 12)) 12 := #v[[2], [3, 5, 8], [0, 4, 7, 11], [1, 4], [2, 3], [1, 6], [5, 7], [2, 6], [1, 9], [8, 10], [9, 11], [2, 10]]
private def witness290 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled290 : Vector Nat 12 := #v[0, 28, 47, 14, 16, 12, 12, 16, 15, 12, 14, 20]
private theorem bfs290 : bfsCheck 12 (adjData adj290) (witnessData witness290) = true := Eq.refl true
private theorem scores290 : scoresCheck 12 2 (witnessData witness290) scaled290.toList = true := Eq.refl true
private theorem margin290 : marginCheck 12 (adjData adj290) scaled290.toList = true := Eq.refl true
private def vertices290 : Vector code290.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code290.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code290.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code290.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code290.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code290.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code290.extra 3))⟩]
private def edges290 : List (code290.Vertex × code290.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code290.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code290.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code290.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code290.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code290.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code290.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code290.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code290.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code290.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code290.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code290.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code290.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code290.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code290.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inl 2)]
private theorem increasing290 : MostafaCompact.increasing (vertices290.toList.map (vertexKey code290)) = true := Eq.refl true
private theorem verticesChecked290 : (letI := codeOrder code290; vertexVector code290.Vertex) = vertices290 :=
  vertexVector_of_increasing code290 vertices290 increasing290
private theorem edgesChecked290 : ((orderedEdges code290) == edges290) = true := Eq.refl true
private theorem adjRaw290 : ((predecessorsFrom code290 vertices290 edges290).toList == adj290.toList) = true := Eq.refl true
private theorem adjChecked290 : (letI := codeOrder code290; indexedPredecessors code290.graph) = adj290 := by
  rw [← predecessorsFrom_eq, verticesChecked290, beq_iff_eq.mp edgesChecked290]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw290)
private theorem checked290 :
    4 * codeD code290 < (Fintype.card code290.Vertex - 6) * codeC code290 :=
  MostafaFinal.strict_of_compact code290 adj290 witness290 scaled290 2
    adjChecked290.symm bfs290 scores290 margin290

private theorem key290 : MostafaFinal.ScoresOn 3 [[32, 290, 291, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code290 [32, 290, 291, 292] (Eq.refl [32, 290, 291, 292]) (by decide) (by decide +kernel) checked290


private def code291 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 3, 3, 3].get⟩
private def adj291 : Vector (List (Fin 12)) 12 := #v[[2], [3, 6, 9], [0, 5, 8, 11], [1, 4], [3, 5], [2, 4], [1, 7], [6, 8], [2, 7], [1, 10], [9, 11], [2, 10]]
private def witness291 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (5, 3), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 3), (0, 1), (4, 3), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(1, 1), (4, 3), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled291 : Vector Nat 12 := #v[0, 81, 141, 40, 40, 52, 40, 40, 52, 40, 40, 52]
private theorem bfs291 : bfsCheck 12 (adjData adj291) (witnessData witness291) = true := Eq.refl true
private theorem scores291 : scoresCheck 12 6 (witnessData witness291) scaled291.toList = true := Eq.refl true
private theorem margin291 : marginCheck 12 (adjData adj291) scaled291.toList = true := Eq.refl true
private def vertices291 : Vector code291.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code291.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code291.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code291.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code291.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code291.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code291.extra 3))⟩]
private def edges291 : List (code291.Vertex × code291.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code291.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code291.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code291.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code291.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code291.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code291.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code291.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code291.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code291.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code291.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code291.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code291.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code291.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code291.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code291.extra 3))⟩, Sum.inl 2)]
private theorem increasing291 : MostafaCompact.increasing (vertices291.toList.map (vertexKey code291)) = true := Eq.refl true
private theorem verticesChecked291 : (letI := codeOrder code291; vertexVector code291.Vertex) = vertices291 :=
  vertexVector_of_increasing code291 vertices291 increasing291
private theorem edgesChecked291 : ((orderedEdges code291) == edges291) = true := Eq.refl true
private theorem adjRaw291 : ((predecessorsFrom code291 vertices291 edges291).toList == adj291.toList) = true := Eq.refl true
private theorem adjChecked291 : (letI := codeOrder code291; indexedPredecessors code291.graph) = adj291 := by
  rw [← predecessorsFrom_eq, verticesChecked291, beq_iff_eq.mp edgesChecked291]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw291)
private theorem checked291 :
    4 * codeD code291 < (Fintype.card code291.Vertex - 6) * codeC code291 :=
  MostafaFinal.strict_of_compact code291 adj291 witness291 scaled291 6
    adjChecked291.symm bfs291 scores291 margin291

private theorem key291 : MostafaFinal.ScoresOn 3 [[32, 291, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code291 [32, 291, 291, 291] (Eq.refl [32, 291, 291, 291]) (by decide) (by decide +kernel) checked291


private def code292 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 2, 6].get⟩
private def adj292 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 5, 11], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness292 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (3, 1), (4, 2), (4, 1), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled292 : Vector Nat 12 := #v[0, 60, 110, 182, 11, 17, 69, 45, 29, 35, 57, 81]
private theorem bfs292 : bfsCheck 12 (adjData adj292) (witnessData witness292) = true := Eq.refl true
private theorem scores292 : scoresCheck 12 6 (witnessData witness292) scaled292.toList = true := Eq.refl true
private theorem margin292 : marginCheck 12 (adjData adj292) scaled292.toList = true := Eq.refl true
private def vertices292 : Vector code292.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code292.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code292.extra 3))⟩]
private def edges292 : List (code292.Vertex × code292.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code292.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code292.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code292.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code292.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code292.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code292.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code292.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code292.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code292.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code292.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inl 2)]
private theorem increasing292 : MostafaCompact.increasing (vertices292.toList.map (vertexKey code292)) = true := Eq.refl true
private theorem verticesChecked292 : (letI := codeOrder code292; vertexVector code292.Vertex) = vertices292 :=
  vertexVector_of_increasing code292 vertices292 increasing292
private theorem edgesChecked292 : ((orderedEdges code292) == edges292) = true := Eq.refl true
private theorem adjRaw292 : ((predecessorsFrom code292 vertices292 edges292).toList == adj292.toList) = true := Eq.refl true
private theorem adjChecked292 : (letI := codeOrder code292; indexedPredecessors code292.graph) = adj292 := by
  rw [← predecessorsFrom_eq, verticesChecked292, beq_iff_eq.mp edgesChecked292]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw292)
private theorem checked292 :
    4 * codeD code292 < (Fintype.card code292.Vertex - 6) * codeC code292 :=
  MostafaFinal.strict_of_compact code292 adj292 witness292 scaled292 6
    adjChecked292.symm bfs292 scores292 margin292

private theorem key292 : MostafaFinal.ScoresOn 3 [[33, 288, 290, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code292 [33, 288, 290, 294] (Eq.refl [33, 288, 290, 294]) (by decide) (by decide +kernel) checked292


private def code293 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 3, 5].get⟩
private def adj293 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 6, 11], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness293 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled293 : Vector Nat 12 := #v[0, 20, 39, 63, 7, 2, 11, 19, 9, 6, 13, 23]
private theorem bfs293 : bfsCheck 12 (adjData adj293) (witnessData witness293) = true := Eq.refl true
private theorem scores293 : scoresCheck 12 2 (witnessData witness293) scaled293.toList = true := Eq.refl true
private theorem margin293 : marginCheck 12 (adjData adj293) scaled293.toList = true := Eq.refl true
private def vertices293 : Vector code293.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code293.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code293.extra 3))⟩]
private def edges293 : List (code293.Vertex × code293.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code293.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code293.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code293.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code293.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code293.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code293.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code293.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code293.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code293.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code293.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inl 2)]
private theorem increasing293 : MostafaCompact.increasing (vertices293.toList.map (vertexKey code293)) = true := Eq.refl true
private theorem verticesChecked293 : (letI := codeOrder code293; vertexVector code293.Vertex) = vertices293 :=
  vertexVector_of_increasing code293 vertices293 increasing293
private theorem edgesChecked293 : ((orderedEdges code293) == edges293) = true := Eq.refl true
private theorem adjRaw293 : ((predecessorsFrom code293 vertices293 edges293).toList == adj293.toList) = true := Eq.refl true
private theorem adjChecked293 : (letI := codeOrder code293; indexedPredecessors code293.graph) = adj293 := by
  rw [← predecessorsFrom_eq, verticesChecked293, beq_iff_eq.mp edgesChecked293]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw293)
private theorem checked293 :
    4 * codeD code293 < (Fintype.card code293.Vertex - 6) * codeC code293 :=
  MostafaFinal.strict_of_compact code293 adj293 witness293 scaled293 2
    adjChecked293.symm bfs293 scores293 margin293

private theorem key293 : MostafaFinal.ScoresOn 3 [[33, 288, 291, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code293 [33, 288, 291, 293] (Eq.refl [33, 288, 291, 293]) (by decide) (by decide +kernel) checked293


private def code294 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 4, 4].get⟩
private def adj294 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 8], [1, 2, 7, 11], [2, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10]]
private def witness294 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled294 : Vector Nat 12 := #v[0, 60, 122, 194, 42, 17, 23, 54, 42, 17, 23, 54]
private theorem bfs294 : bfsCheck 12 (adjData adj294) (witnessData witness294) = true := Eq.refl true
private theorem scores294 : scoresCheck 12 6 (witnessData witness294) scaled294.toList = true := Eq.refl true
private theorem margin294 : marginCheck 12 (adjData adj294) scaled294.toList = true := Eq.refl true
private def vertices294 : Vector code294.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code294.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code294.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code294.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code294.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code294.extra 3))⟩]
private def edges294 : List (code294.Vertex × code294.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code294.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code294.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code294.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code294.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code294.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code294.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code294.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code294.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code294.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code294.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code294.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code294.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code294.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code294.extra 3))⟩, Sum.inl 2)]
private theorem increasing294 : MostafaCompact.increasing (vertices294.toList.map (vertexKey code294)) = true := Eq.refl true
private theorem verticesChecked294 : (letI := codeOrder code294; vertexVector code294.Vertex) = vertices294 :=
  vertexVector_of_increasing code294 vertices294 increasing294
private theorem edgesChecked294 : ((orderedEdges code294) == edges294) = true := Eq.refl true
private theorem adjRaw294 : ((predecessorsFrom code294 vertices294 edges294).toList == adj294.toList) = true := Eq.refl true
private theorem adjChecked294 : (letI := codeOrder code294; indexedPredecessors code294.graph) = adj294 := by
  rw [← predecessorsFrom_eq, verticesChecked294, beq_iff_eq.mp edgesChecked294]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw294)
private theorem checked294 :
    4 * codeD code294 < (Fintype.card code294.Vertex - 6) * codeC code294 :=
  MostafaFinal.strict_of_compact code294 adj294 witness294 scaled294 6
    adjChecked294.symm bfs294 scores294 margin294

private theorem key294 : MostafaFinal.ScoresOn 3 [[33, 288, 292, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code294 [33, 288, 292, 292] (Eq.refl [33, 288, 292, 292]) (by decide) (by decide +kernel) checked294


private def code295 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 1, 6].get⟩
private def adj295 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 6], [1, 4, 5, 11], [2, 3], [2, 3], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness295 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled295 : Vector Nat 12 := #v[0, 20, 27, 55, 12, 12, 20, 14, 12, 16, 22, 28]
private theorem bfs295 : bfsCheck 12 (adjData adj295) (witnessData witness295) = true := Eq.refl true
private theorem scores295 : scoresCheck 12 2 (witnessData witness295) scaled295.toList = true := Eq.refl true
private theorem margin295 : marginCheck 12 (adjData adj295) scaled295.toList = true := Eq.refl true
private def vertices295 : Vector code295.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code295.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code295.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code295.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code295.extra 3))⟩]
private def edges295 : List (code295.Vertex × code295.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code295.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code295.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code295.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code295.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code295.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code295.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code295.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code295.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code295.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code295.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code295.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code295.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code295.extra 3))⟩, Sum.inl 2)]
private theorem increasing295 : MostafaCompact.increasing (vertices295.toList.map (vertexKey code295)) = true := Eq.refl true
private theorem verticesChecked295 : (letI := codeOrder code295; vertexVector code295.Vertex) = vertices295 :=
  vertexVector_of_increasing code295 vertices295 increasing295
private theorem edgesChecked295 : ((orderedEdges code295) == edges295) = true := Eq.refl true
private theorem adjRaw295 : ((predecessorsFrom code295 vertices295 edges295).toList == adj295.toList) = true := Eq.refl true
private theorem adjChecked295 : (letI := codeOrder code295; indexedPredecessors code295.graph) = adj295 := by
  rw [← predecessorsFrom_eq, verticesChecked295, beq_iff_eq.mp edgesChecked295]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw295)
private theorem checked295 :
    4 * codeD code295 < (Fintype.card code295.Vertex - 6) * codeC code295 :=
  MostafaFinal.strict_of_compact code295 adj295 witness295 scaled295 2
    adjChecked295.symm bfs295 scores295 margin295

private theorem key295 : MostafaFinal.ScoresOn 3 [[33, 289, 289, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code295 [33, 289, 289, 294] (Eq.refl [33, 289, 289, 294]) (by decide) (by decide +kernel) checked295


private def code296 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 2, 5].get⟩
private def adj296 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 7], [1, 4, 6, 11], [2, 3], [2, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness296 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled296 : Vector Nat 12 := #v[0, 20, 27, 57, 19, 6, 10, 17, 11, 11, 17, 25]
private theorem bfs296 : bfsCheck 12 (adjData adj296) (witnessData witness296) = true := Eq.refl true
private theorem scores296 : scoresCheck 12 2 (witnessData witness296) scaled296.toList = true := Eq.refl true
private theorem margin296 : marginCheck 12 (adjData adj296) scaled296.toList = true := Eq.refl true
private def vertices296 : Vector code296.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code296.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code296.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code296.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code296.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code296.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code296.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code296.extra 3))⟩]
private def edges296 : List (code296.Vertex × code296.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code296.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code296.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code296.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code296.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code296.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code296.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code296.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code296.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code296.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code296.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code296.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code296.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code296.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code296.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code296.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code296.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code296.extra 3))⟩, Sum.inl 2)]
private theorem increasing296 : MostafaCompact.increasing (vertices296.toList.map (vertexKey code296)) = true := Eq.refl true
private theorem verticesChecked296 : (letI := codeOrder code296; vertexVector code296.Vertex) = vertices296 :=
  vertexVector_of_increasing code296 vertices296 increasing296
private theorem edgesChecked296 : ((orderedEdges code296) == edges296) = true := Eq.refl true
private theorem adjRaw296 : ((predecessorsFrom code296 vertices296 edges296).toList == adj296.toList) = true := Eq.refl true
private theorem adjChecked296 : (letI := codeOrder code296; indexedPredecessors code296.graph) = adj296 := by
  rw [← predecessorsFrom_eq, verticesChecked296, beq_iff_eq.mp edgesChecked296]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw296)
private theorem checked296 :
    4 * codeD code296 < (Fintype.card code296.Vertex - 6) * codeC code296 :=
  MostafaFinal.strict_of_compact code296 adj296 witness296 scaled296 2
    adjChecked296.symm bfs296 scores296 margin296

private theorem key296 : MostafaFinal.ScoresOn 3 [[33, 289, 290, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code296 [33, 289, 290, 293] (Eq.refl [33, 289, 290, 293]) (by decide) (by decide +kernel) checked296


private def code297 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 3, 4].get⟩
private def adj297 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 8], [1, 4, 7, 11], [2, 3], [2, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10]]
private def witness297 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled297 : Vector Nat 12 := #v[0, 20, 29, 59, 20, 9, 8, 15, 12, 8, 12, 20]
private theorem bfs297 : bfsCheck 12 (adjData adj297) (witnessData witness297) = true := Eq.refl true
private theorem scores297 : scoresCheck 12 2 (witnessData witness297) scaled297.toList = true := Eq.refl true
private theorem margin297 : marginCheck 12 (adjData adj297) scaled297.toList = true := Eq.refl true
private def vertices297 : Vector code297.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code297.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code297.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code297.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code297.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code297.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code297.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code297.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code297.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code297.extra 3))⟩]
private def edges297 : List (code297.Vertex × code297.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code297.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code297.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code297.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code297.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code297.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code297.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code297.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code297.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code297.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code297.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code297.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code297.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code297.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code297.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code297.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code297.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code297.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code297.extra 3))⟩, Sum.inl 2)]
private theorem increasing297 : MostafaCompact.increasing (vertices297.toList.map (vertexKey code297)) = true := Eq.refl true
private theorem verticesChecked297 : (letI := codeOrder code297; vertexVector code297.Vertex) = vertices297 :=
  vertexVector_of_increasing code297 vertices297 increasing297
private theorem edgesChecked297 : ((orderedEdges code297) == edges297) = true := Eq.refl true
private theorem adjRaw297 : ((predecessorsFrom code297 vertices297 edges297).toList == adj297.toList) = true := Eq.refl true
private theorem adjChecked297 : (letI := codeOrder code297; indexedPredecessors code297.graph) = adj297 := by
  rw [← predecessorsFrom_eq, verticesChecked297, beq_iff_eq.mp edgesChecked297]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw297)
private theorem checked297 :
    4 * codeD code297 < (Fintype.card code297.Vertex - 6) * codeC code297 :=
  MostafaFinal.strict_of_compact code297 adj297 witness297 scaled297 2
    adjChecked297.symm bfs297 scores297 margin297

private theorem key297 : MostafaFinal.ScoresOn 3 [[33, 289, 291, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code297 [33, 289, 291, 292] (Eq.refl [33, 289, 291, 292]) (by decide) (by decide +kernel) checked297

def keys : List (List ℕ) := [[32, 288, 290, 295],
  [32, 288, 291, 294],
  [32, 288, 292, 293],
  [32, 289, 289, 295],
  [32, 289, 290, 294],
  [32, 289, 291, 293],
  [32, 289, 292, 292],
  [32, 290, 290, 293],
  [32, 290, 291, 292],
  [32, 291, 291, 291],
  [33, 288, 290, 294],
  [33, 288, 291, 293],
  [33, 288, 292, 292],
  [33, 289, 289, 294],
  [33, 289, 290, 293],
  [33, 289, 291, 292]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key282, MostafaFinal.scoresOn_append.mpr
        ⟨key283, MostafaFinal.scoresOn_append.mpr
          ⟨key284, MostafaFinal.scoresOn_append.mpr
            ⟨key285, MostafaFinal.scoresOn_append.mpr
              ⟨key286, MostafaFinal.scoresOn_append.mpr
                ⟨key287, MostafaFinal.scoresOn_append.mpr
                  ⟨key288, MostafaFinal.scoresOn_append.mpr
                    ⟨key289, MostafaFinal.scoresOn_append.mpr
                      ⟨key290, MostafaFinal.scoresOn_append.mpr
                        ⟨key291, MostafaFinal.scoresOn_append.mpr
                          ⟨key292, MostafaFinal.scoresOn_append.mpr
                            ⟨key293, MostafaFinal.scoresOn_append.mpr
                              ⟨key294, MostafaFinal.scoresOn_append.mpr
                                ⟨key295, MostafaFinal.scoresOn_append.mpr
                                  ⟨key296, key297⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At282N16
