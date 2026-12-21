/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At122N16
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify the strict native score inequalities for a consecutive block of core-order 5 keys. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.ScoreListAssembly

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Orbit5At122N16

private def code122 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 1, 1, 2].get⟩
private def adj122 : Vector (List (Fin 10)) 10 := #v[[4], [4], [5, 6, 7], [5, 6, 8], [0, 1, 7, 9], [2, 3], [2, 3], [2, 4], [3, 9], [4, 8]]
private def witness122 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (3, 1), (4, 1), (1, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (1, 1), (3, 2), (3, 1)], #v[(4, 1), (4, 1), (2, 2), (0, 1), (3, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1)], #v[(1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (4, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 2), (0, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled122 : Vector Nat 10 := #v[0, 0, 19, 11, 36, 3, 3, 20, 12, 14]
private theorem bfs122 : bfsCheck 10 (adjData adj122) (witnessData witness122) = true := Eq.refl true
private theorem scores122 : scoresCheck 10 2 (witnessData witness122) scaled122.toList = true := Eq.refl true
private theorem margin122 : marginCheck 10 (adjData adj122) scaled122.toList = true := Eq.refl true
private def vertices122 : Vector code122.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code122.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code122.extra 5))⟩]
private def edges122 : List (code122.Vertex × code122.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code122.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code122.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code122.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code122.extra 5))⟩, Sum.inl 4)]
private theorem increasing122 : MostafaCompact.increasing (vertices122.toList.map (vertexKey code122)) = true := Eq.refl true
private theorem verticesChecked122 : (letI := codeOrder code122; vertexVector code122.Vertex) = vertices122 :=
  vertexVector_of_increasing code122 vertices122 increasing122
private theorem edgesChecked122 : ((orderedEdges code122) == edges122) = true := Eq.refl true
private theorem adjRaw122 : ((predecessorsFrom code122 vertices122 edges122).toList == adj122.toList) = true := Eq.refl true
private theorem adjChecked122 : (letI := codeOrder code122; indexedPredecessors code122.graph) = adj122 := by
  rw [← predecessorsFrom_eq, verticesChecked122, beq_iff_eq.mp edgesChecked122]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw122)
private theorem checked122 :
    4 * codeD code122 < (Fintype.card code122.Vertex - 6) * codeC code122 :=
  MostafaFinal.strict_of_compact code122 adj122 witness122 scaled122 2
    adjChecked122.symm bfs122 scores122 margin122

private theorem key122 : MostafaFinal.ScoresOn 5 [[64, 320, 561, 561, 577, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code122 [64, 320, 561, 561, 577, 834] (Eq.refl [64, 320, 561, 561, 577, 834]) (by decide) (by decide +kernel) checked122


private def code123 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 2, 0, 2].get⟩
private def adj123 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 6], [5, 7, 8], [0, 1, 2, 9], [2, 3], [2, 7], [3, 6], [3, 9], [4, 8]]
private def witness123 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (4, 2), (1, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (4, 2), (1, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (4, 2), (2, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(1, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1)], #v[(3, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1), (1, 1), (0, 1)]]
private def scaled123 : Vector Nat 10 := #v[0, 0, 26, 12, 36, 6, 8, 4, 8, 10]
private theorem bfs123 : bfsCheck 10 (adjData adj123) (witnessData witness123) = true := Eq.refl true
private theorem scores123 : scoresCheck 10 2 (witnessData witness123) scaled123.toList = true := Eq.refl true
private theorem margin123 : marginCheck 10 (adjData adj123) scaled123.toList = true := Eq.refl true
private def vertices123 : Vector code123.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code123.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code123.extra 5))⟩]
private def edges123 : List (code123.Vertex × code123.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code123.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code123.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code123.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code123.extra 5))⟩, Sum.inl 4)]
private theorem increasing123 : MostafaCompact.increasing (vertices123.toList.map (vertexKey code123)) = true := Eq.refl true
private theorem verticesChecked123 : (letI := codeOrder code123; vertexVector code123.Vertex) = vertices123 :=
  vertexVector_of_increasing code123 vertices123 increasing123
private theorem edgesChecked123 : ((orderedEdges code123) == edges123) = true := Eq.refl true
private theorem adjRaw123 : ((predecessorsFrom code123 vertices123 edges123).toList == adj123.toList) = true := Eq.refl true
private theorem adjChecked123 : (letI := codeOrder code123; indexedPredecessors code123.graph) = adj123 := by
  rw [← predecessorsFrom_eq, verticesChecked123, beq_iff_eq.mp edgesChecked123]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw123)
private theorem checked123 :
    4 * codeD code123 < (Fintype.card code123.Vertex - 6) * codeC code123 :=
  MostafaFinal.strict_of_compact code123 adj123 witness123 scaled123 2
    adjChecked123.symm bfs123 scores123 margin123

private theorem key123 : MostafaFinal.ScoresOn 5 [[64, 320, 561, 562, 576, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code123 [64, 320, 561, 562, 576, 834] (Eq.refl [64, 320, 561, 562, 576, 834]) (by decide) (by decide +kernel) checked123


private def code124 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 2, 1, 1].get⟩
private def adj124 : Vector (List (Fin 10)) 10 := #v[[4], [4], [5, 6, 8], [5, 7, 9], [0, 1, 8, 9], [2, 3], [2, 7], [3, 6], [2, 4], [3, 4]]
private def witness124 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (4, 1), (2, 1), (2, 1)], #v[(2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (4, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (1, 1)], #v[(1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (3, 1), (1, 1), (1, 1)], #v[(4, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (2, 1)], #v[(2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1)]]
private def scaled124 : Vector Nat 10 := #v[0, 0, 18, 18, 34, 4, 4, 4, 16, 16]
private theorem bfs124 : bfsCheck 10 (adjData adj124) (witnessData witness124) = true := Eq.refl true
private theorem scores124 : scoresCheck 10 2 (witnessData witness124) scaled124.toList = true := Eq.refl true
private theorem margin124 : marginCheck 10 (adjData adj124) scaled124.toList = true := Eq.refl true
private def vertices124 : Vector code124.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code124.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code124.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code124.extra 5))⟩]
private def edges124 : List (code124.Vertex × code124.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code124.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code124.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code124.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code124.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code124.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code124.extra 5))⟩, Sum.inl 4)]
private theorem increasing124 : MostafaCompact.increasing (vertices124.toList.map (vertexKey code124)) = true := Eq.refl true
private theorem verticesChecked124 : (letI := codeOrder code124; vertexVector code124.Vertex) = vertices124 :=
  vertexVector_of_increasing code124 vertices124 increasing124
private theorem edgesChecked124 : ((orderedEdges code124) == edges124) = true := Eq.refl true
private theorem adjRaw124 : ((predecessorsFrom code124 vertices124 edges124).toList == adj124.toList) = true := Eq.refl true
private theorem adjChecked124 : (letI := codeOrder code124; indexedPredecessors code124.graph) = adj124 := by
  rw [← predecessorsFrom_eq, verticesChecked124, beq_iff_eq.mp edgesChecked124]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw124)
private theorem checked124 :
    4 * codeD code124 < (Fintype.card code124.Vertex - 6) * codeC code124 :=
  MostafaFinal.strict_of_compact code124 adj124 witness124 scaled124 2
    adjChecked124.symm bfs124 scores124 margin124

private theorem key124 : MostafaFinal.ScoresOn 5 [[64, 320, 561, 562, 577, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code124 [64, 320, 561, 562, 577, 833] (Eq.refl [64, 320, 561, 562, 577, 833]) (by decide) (by decide +kernel) checked124


private def code125 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 3, 0, 1].get⟩
private def adj125 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 6], [5, 8, 9], [0, 1, 2, 9], [2, 3], [2, 7], [6, 8], [3, 7], [3, 4]]
private def witness125 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]
private def scaled125 : Vector Nat 10 := #v[0, 0, 24, 16, 34, 4, 10, 4, 6, 12]
private theorem bfs125 : bfsCheck 10 (adjData adj125) (witnessData witness125) = true := Eq.refl true
private theorem scores125 : scoresCheck 10 2 (witnessData witness125) scaled125.toList = true := Eq.refl true
private theorem margin125 : marginCheck 10 (adjData adj125) scaled125.toList = true := Eq.refl true
private def vertices125 : Vector code125.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code125.extra 5))⟩]
private def edges125 : List (code125.Vertex × code125.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code125.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code125.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code125.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code125.extra 5))⟩, Sum.inl 4)]
private theorem increasing125 : MostafaCompact.increasing (vertices125.toList.map (vertexKey code125)) = true := Eq.refl true
private theorem verticesChecked125 : (letI := codeOrder code125; vertexVector code125.Vertex) = vertices125 :=
  vertexVector_of_increasing code125 vertices125 increasing125
private theorem edgesChecked125 : ((orderedEdges code125) == edges125) = true := Eq.refl true
private theorem adjRaw125 : ((predecessorsFrom code125 vertices125 edges125).toList == adj125.toList) = true := Eq.refl true
private theorem adjChecked125 : (letI := codeOrder code125; indexedPredecessors code125.graph) = adj125 := by
  rw [← predecessorsFrom_eq, verticesChecked125, beq_iff_eq.mp edgesChecked125]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw125)
private theorem checked125 :
    4 * codeD code125 < (Fintype.card code125.Vertex - 6) * codeC code125 :=
  MostafaFinal.strict_of_compact code125 adj125 witness125 scaled125 2
    adjChecked125.symm bfs125 scores125 margin125

private theorem key125 : MostafaFinal.ScoresOn 5 [[64, 320, 561, 563, 576, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code125 [64, 320, 561, 563, 576, 833] (Eq.refl [64, 320, 561, 563, 576, 833]) (by decide) (by decide +kernel) checked125


private def code126 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 4, 0, 0].get⟩
private def adj126 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 6], [4, 5, 9], [0, 1, 2, 3], [2, 3], [2, 7], [6, 8], [7, 9], [3, 8]]
private def witness126 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 2), (3, 2), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled126 : Vector Nat 10 := #v[0, 0, 21, 21, 33, 3, 12, 6, 6, 12]
private theorem bfs126 : bfsCheck 10 (adjData adj126) (witnessData witness126) = true := Eq.refl true
private theorem scores126 : scoresCheck 10 2 (witnessData witness126) scaled126.toList = true := Eq.refl true
private theorem margin126 : marginCheck 10 (adjData adj126) scaled126.toList = true := Eq.refl true
private def vertices126 : Vector code126.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code126.extra 3))⟩]
private def edges126 : List (code126.Vertex × code126.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing126 : MostafaCompact.increasing (vertices126.toList.map (vertexKey code126)) = true := Eq.refl true
private theorem verticesChecked126 : (letI := codeOrder code126; vertexVector code126.Vertex) = vertices126 :=
  vertexVector_of_increasing code126 vertices126 increasing126
private theorem edgesChecked126 : ((orderedEdges code126) == edges126) = true := Eq.refl true
private theorem adjRaw126 : ((predecessorsFrom code126 vertices126 edges126).toList == adj126.toList) = true := Eq.refl true
private theorem adjChecked126 : (letI := codeOrder code126; indexedPredecessors code126.graph) = adj126 := by
  rw [← predecessorsFrom_eq, verticesChecked126, beq_iff_eq.mp edgesChecked126]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw126)
private theorem checked126 :
    4 * codeD code126 < (Fintype.card code126.Vertex - 6) * codeC code126 :=
  MostafaFinal.strict_of_compact code126 adj126 witness126 scaled126 2
    adjChecked126.symm bfs126 scores126 margin126

private theorem key126 : MostafaFinal.ScoresOn 5 [[64, 320, 561, 564, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code126 [64, 320, 561, 564, 576, 832] (Eq.refl [64, 320, 561, 564, 576, 832]) (by decide) (by decide +kernel) checked126


private def code127 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 2, 2, 0, 1].get⟩
private def adj127 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 7], [6, 8, 9], [0, 1, 2, 9], [2, 6], [3, 5], [2, 8], [3, 7], [3, 4]]
private def witness127 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 2), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 2), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (3, 3), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (3, 3), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 2), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 2)], #v[(4, 2), (4, 2), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 2)], #v[(4, 2), (4, 2), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled127 : Vector Nat 10 := #v[0, 0, 72, 48, 104, 20, 14, 20, 14, 38]
private theorem bfs127 : bfsCheck 10 (adjData adj127) (witnessData witness127) = true := Eq.refl true
private theorem scores127 : scoresCheck 10 6 (witnessData witness127) scaled127.toList = true := Eq.refl true
private theorem margin127 : marginCheck 10 (adjData adj127) scaled127.toList = true := Eq.refl true
private def vertices127 : Vector code127.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code127.extra 5))⟩]
private def edges127 : List (code127.Vertex × code127.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code127.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code127.extra 5))⟩, Sum.inl 4)]
private theorem increasing127 : MostafaCompact.increasing (vertices127.toList.map (vertexKey code127)) = true := Eq.refl true
private theorem verticesChecked127 : (letI := codeOrder code127; vertexVector code127.Vertex) = vertices127 :=
  vertexVector_of_increasing code127 vertices127 increasing127
private theorem edgesChecked127 : ((orderedEdges code127) == edges127) = true := Eq.refl true
private theorem adjRaw127 : ((predecessorsFrom code127 vertices127 edges127).toList == adj127.toList) = true := Eq.refl true
private theorem adjChecked127 : (letI := codeOrder code127; indexedPredecessors code127.graph) = adj127 := by
  rw [← predecessorsFrom_eq, verticesChecked127, beq_iff_eq.mp edgesChecked127]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw127)
private theorem checked127 :
    4 * codeD code127 < (Fintype.card code127.Vertex - 6) * codeC code127 :=
  MostafaFinal.strict_of_compact code127 adj127 witness127 scaled127 6
    adjChecked127.symm bfs127 scores127 margin127

private theorem key127 : MostafaFinal.ScoresOn 5 [[64, 320, 562, 562, 576, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code127 [64, 320, 562, 562, 576, 833] (Eq.refl [64, 320, 562, 562, 576, 833]) (by decide) (by decide +kernel) checked127


private def code128 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 2, 3, 0, 0].get⟩
private def adj128 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 7], [4, 6, 9], [0, 1, 2, 3], [2, 6], [3, 5], [2, 8], [7, 9], [3, 8]]
private def witness128 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (4, 2), (2, 1), (2, 1), (3, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled128 : Vector Nat 10 := #v[0, 0, 22, 22, 34, 4, 4, 8, 4, 8]
private theorem bfs128 : bfsCheck 10 (adjData adj128) (witnessData witness128) = true := Eq.refl true
private theorem scores128 : scoresCheck 10 2 (witnessData witness128) scaled128.toList = true := Eq.refl true
private theorem margin128 : marginCheck 10 (adjData adj128) scaled128.toList = true := Eq.refl true
private def vertices128 : Vector code128.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code128.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code128.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code128.extra 3))⟩]
private def edges128 : List (code128.Vertex × code128.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code128.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code128.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code128.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code128.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code128.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code128.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing128 : MostafaCompact.increasing (vertices128.toList.map (vertexKey code128)) = true := Eq.refl true
private theorem verticesChecked128 : (letI := codeOrder code128; vertexVector code128.Vertex) = vertices128 :=
  vertexVector_of_increasing code128 vertices128 increasing128
private theorem edgesChecked128 : ((orderedEdges code128) == edges128) = true := Eq.refl true
private theorem adjRaw128 : ((predecessorsFrom code128 vertices128 edges128).toList == adj128.toList) = true := Eq.refl true
private theorem adjChecked128 : (letI := codeOrder code128; indexedPredecessors code128.graph) = adj128 := by
  rw [← predecessorsFrom_eq, verticesChecked128, beq_iff_eq.mp edgesChecked128]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw128)
private theorem checked128 :
    4 * codeD code128 < (Fintype.card code128.Vertex - 6) * codeC code128 :=
  MostafaFinal.strict_of_compact code128 adj128 witness128 scaled128 2
    adjChecked128.symm bfs128 scores128 margin128

private theorem key128 : MostafaFinal.ScoresOn 5 [[64, 320, 562, 563, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code128 [64, 320, 562, 563, 576, 832] (Eq.refl [64, 320, 562, 563, 576, 832]) (by decide) (by decide +kernel) checked128


private def code129 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 0, 2, 0, 2].get⟩
private def adj129 : Vector (List (Fin 10)) 10 := #v[[5], [3], [4, 5, 6], [1, 5], [2, 7, 8], [0, 2, 3, 9], [2, 7], [4, 6], [4, 9], [5, 8]]
private def witness129 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1)], #v[(4, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (0, 1)]]
private def scaled129 : Vector Nat 10 := #v[0, 0, 28, 16, 13, 44, 5, 2, 4, 8]
private theorem bfs129 : bfsCheck 10 (adjData adj129) (witnessData witness129) = true := Eq.refl true
private theorem scores129 : scoresCheck 10 2 (witnessData witness129) scaled129.toList = true := Eq.refl true
private theorem margin129 : marginCheck 10 (adjData adj129) scaled129.toList = true := Eq.refl true
private def vertices129 : Vector code129.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code129.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code129.extra 5))⟩]
private def edges129 : List (code129.Vertex × code129.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code129.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code129.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code129.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code129.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code129.extra 5))⟩, Sum.inl 4)]
private theorem increasing129 : MostafaCompact.increasing (vertices129.toList.map (vertexKey code129)) = true := Eq.refl true
private theorem verticesChecked129 : (letI := codeOrder code129; vertexVector code129.Vertex) = vertices129 :=
  vertexVector_of_increasing code129 vertices129 increasing129
private theorem edgesChecked129 : ((orderedEdges code129) == edges129) = true := Eq.refl true
private theorem adjRaw129 : ((predecessorsFrom code129 vertices129 edges129).toList == adj129.toList) = true := Eq.refl true
private theorem adjChecked129 : (letI := codeOrder code129; indexedPredecessors code129.graph) = adj129 := by
  rw [← predecessorsFrom_eq, verticesChecked129, beq_iff_eq.mp edgesChecked129]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw129)
private theorem checked129 :
    4 * codeD code129 < (Fintype.card code129.Vertex - 6) * codeC code129 :=
  MostafaFinal.strict_of_compact code129 adj129 witness129 scaled129 2
    adjChecked129.symm bfs129 scores129 margin129

private theorem key129 : MostafaFinal.ScoresOn 5 [[64, 321, 560, 562, 576, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code129 [64, 321, 560, 562, 576, 834] (Eq.refl [64, 321, 560, 562, 576, 834]) (by decide) (by decide +kernel) checked129


private def code130 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 0, 2, 1, 1].get⟩
private def adj130 : Vector (List (Fin 10)) 10 := #v[[5], [3], [4, 6, 8], [1, 5], [2, 7, 9], [0, 3, 8, 9], [2, 7], [4, 6], [2, 5], [4, 5]]
private def witness130 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (2, 1)], #v[(3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (1, 1)], #v[(4, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1)]]
private def scaled130 : Vector Nat 10 := #v[0, 0, 16, 16, 16, 42, 2, 2, 16, 16]
private theorem bfs130 : bfsCheck 10 (adjData adj130) (witnessData witness130) = true := Eq.refl true
private theorem scores130 : scoresCheck 10 2 (witnessData witness130) scaled130.toList = true := Eq.refl true
private theorem margin130 : marginCheck 10 (adjData adj130) scaled130.toList = true := Eq.refl true
private def vertices130 : Vector code130.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code130.extra 5))⟩]
private def edges130 : List (code130.Vertex × code130.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code130.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code130.extra 5))⟩, Sum.inl 4)]
private theorem increasing130 : MostafaCompact.increasing (vertices130.toList.map (vertexKey code130)) = true := Eq.refl true
private theorem verticesChecked130 : (letI := codeOrder code130; vertexVector code130.Vertex) = vertices130 :=
  vertexVector_of_increasing code130 vertices130 increasing130
private theorem edgesChecked130 : ((orderedEdges code130) == edges130) = true := Eq.refl true
private theorem adjRaw130 : ((predecessorsFrom code130 vertices130 edges130).toList == adj130.toList) = true := Eq.refl true
private theorem adjChecked130 : (letI := codeOrder code130; indexedPredecessors code130.graph) = adj130 := by
  rw [← predecessorsFrom_eq, verticesChecked130, beq_iff_eq.mp edgesChecked130]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw130)
private theorem checked130 :
    4 * codeD code130 < (Fintype.card code130.Vertex - 6) * codeC code130 :=
  MostafaFinal.strict_of_compact code130 adj130 witness130 scaled130 2
    adjChecked130.symm bfs130 scores130 margin130

private theorem key130 : MostafaFinal.ScoresOn 5 [[64, 321, 560, 562, 577, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code130 [64, 321, 560, 562, 577, 833] (Eq.refl [64, 321, 560, 562, 577, 833]) (by decide) (by decide +kernel) checked130


private def code131 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 0, 3, 0, 1].get⟩
private def adj131 : Vector (List (Fin 10)) 10 := #v[[5], [3], [4, 5, 6], [1, 5], [2, 8, 9], [0, 2, 3, 9], [2, 7], [6, 8], [4, 7], [4, 5]]
private def witness131 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 1), (4, 2), (2, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (4, 1), (5, 1), (5, 2), (3, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (3, 1), (4, 1), (4, 2), (2, 1)], #v[(3, 2), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 2), (1, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 2), (5, 2), (2, 1), (4, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1)]]
private def scaled131 : Vector Nat 10 := #v[0, 0, 28, 16, 16, 42, 10, 2, 4, 8]
private theorem bfs131 : bfsCheck 10 (adjData adj131) (witnessData witness131) = true := Eq.refl true
private theorem scores131 : scoresCheck 10 2 (witnessData witness131) scaled131.toList = true := Eq.refl true
private theorem margin131 : marginCheck 10 (adjData adj131) scaled131.toList = true := Eq.refl true
private def vertices131 : Vector code131.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code131.extra 5))⟩]
private def edges131 : List (code131.Vertex × code131.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code131.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code131.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code131.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code131.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code131.extra 5))⟩, Sum.inl 4)]
private theorem increasing131 : MostafaCompact.increasing (vertices131.toList.map (vertexKey code131)) = true := Eq.refl true
private theorem verticesChecked131 : (letI := codeOrder code131; vertexVector code131.Vertex) = vertices131 :=
  vertexVector_of_increasing code131 vertices131 increasing131
private theorem edgesChecked131 : ((orderedEdges code131) == edges131) = true := Eq.refl true
private theorem adjRaw131 : ((predecessorsFrom code131 vertices131 edges131).toList == adj131.toList) = true := Eq.refl true
private theorem adjChecked131 : (letI := codeOrder code131; indexedPredecessors code131.graph) = adj131 := by
  rw [← predecessorsFrom_eq, verticesChecked131, beq_iff_eq.mp edgesChecked131]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw131)
private theorem checked131 :
    4 * codeD code131 < (Fintype.card code131.Vertex - 6) * codeC code131 :=
  MostafaFinal.strict_of_compact code131 adj131 witness131 scaled131 2
    adjChecked131.symm bfs131 scores131 margin131

private theorem key131 : MostafaFinal.ScoresOn 5 [[64, 321, 560, 563, 576, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code131 [64, 321, 560, 563, 576, 833] (Eq.refl [64, 321, 560, 563, 576, 833]) (by decide) (by decide +kernel) checked131


private def code132 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 0, 4, 0, 0].get⟩
private def adj132 : Vector (List (Fin 10)) 10 := #v[[5], [3], [4, 5, 6], [1, 5], [2, 5, 9], [0, 2, 3, 4], [2, 7], [6, 8], [7, 9], [4, 8]]
private def witness132 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 2), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled132 : Vector Nat 10 := #v[0, 0, 20, 16, 20, 40, 12, 4, 4, 12]
private theorem bfs132 : bfsCheck 10 (adjData adj132) (witnessData witness132) = true := Eq.refl true
private theorem scores132 : scoresCheck 10 2 (witnessData witness132) scaled132.toList = true := Eq.refl true
private theorem margin132 : marginCheck 10 (adjData adj132) scaled132.toList = true := Eq.refl true
private def vertices132 : Vector code132.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code132.extra 3))⟩]
private def edges132 : List (code132.Vertex × code132.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code132.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code132.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code132.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing132 : MostafaCompact.increasing (vertices132.toList.map (vertexKey code132)) = true := Eq.refl true
private theorem verticesChecked132 : (letI := codeOrder code132; vertexVector code132.Vertex) = vertices132 :=
  vertexVector_of_increasing code132 vertices132 increasing132
private theorem edgesChecked132 : ((orderedEdges code132) == edges132) = true := Eq.refl true
private theorem adjRaw132 : ((predecessorsFrom code132 vertices132 edges132).toList == adj132.toList) = true := Eq.refl true
private theorem adjChecked132 : (letI := codeOrder code132; indexedPredecessors code132.graph) = adj132 := by
  rw [← predecessorsFrom_eq, verticesChecked132, beq_iff_eq.mp edgesChecked132]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw132)
private theorem checked132 :
    4 * codeD code132 < (Fintype.card code132.Vertex - 6) * codeC code132 :=
  MostafaFinal.strict_of_compact code132 adj132 witness132 scaled132 2
    adjChecked132.symm bfs132 scores132 margin132

private theorem key132 : MostafaFinal.ScoresOn 5 [[64, 321, 560, 564, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code132 [64, 321, 560, 564, 576, 832] (Eq.refl [64, 321, 560, 564, 576, 832]) (by decide) (by decide +kernel) checked132


private def code133 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 1, 1, 0, 2].get⟩
private def adj133 : Vector (List (Fin 10)) 10 := #v[[5], [3], [5, 6, 7], [1, 5], [6, 7, 8], [0, 2, 3, 9], [2, 4], [2, 4], [4, 9], [5, 8]]
private def witness133 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (4, 3), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (5, 3), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (3, 3), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 3), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 3), (5, 3), (2, 2), (4, 3), (0, 1), (3, 3), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 2)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (2, 1), (3, 2)], #v[(3, 1), (4, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2), (1, 1), (0, 1)]]
private def scaled133 : Vector Nat 10 := #v[0, 0, 73, 48, 25, 134, 13, 13, 20, 34]
private theorem bfs133 : bfsCheck 10 (adjData adj133) (witnessData witness133) = true := Eq.refl true
private theorem scores133 : scoresCheck 10 6 (witnessData witness133) scaled133.toList = true := Eq.refl true
private theorem margin133 : marginCheck 10 (adjData adj133) scaled133.toList = true := Eq.refl true
private def vertices133 : Vector code133.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code133.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code133.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code133.extra 5))⟩]
private def edges133 : List (code133.Vertex × code133.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code133.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code133.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code133.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code133.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code133.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code133.extra 5))⟩, Sum.inl 4)]
private theorem increasing133 : MostafaCompact.increasing (vertices133.toList.map (vertexKey code133)) = true := Eq.refl true
private theorem verticesChecked133 : (letI := codeOrder code133; vertexVector code133.Vertex) = vertices133 :=
  vertexVector_of_increasing code133 vertices133 increasing133
private theorem edgesChecked133 : ((orderedEdges code133) == edges133) = true := Eq.refl true
private theorem adjRaw133 : ((predecessorsFrom code133 vertices133 edges133).toList == adj133.toList) = true := Eq.refl true
private theorem adjChecked133 : (letI := codeOrder code133; indexedPredecessors code133.graph) = adj133 := by
  rw [← predecessorsFrom_eq, verticesChecked133, beq_iff_eq.mp edgesChecked133]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw133)
private theorem checked133 :
    4 * codeD code133 < (Fintype.card code133.Vertex - 6) * codeC code133 :=
  MostafaFinal.strict_of_compact code133 adj133 witness133 scaled133 6
    adjChecked133.symm bfs133 scores133 margin133

private theorem key133 : MostafaFinal.ScoresOn 5 [[64, 321, 561, 561, 576, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code133 [64, 321, 561, 561, 576, 834] (Eq.refl [64, 321, 561, 561, 576, 834]) (by decide) (by decide +kernel) checked133


private def code134 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 1, 1, 1, 1].get⟩
private def adj134 : Vector (List (Fin 10)) 10 := #v[[5], [3], [6, 7, 8], [1, 5], [6, 7, 9], [0, 3, 8, 9], [2, 4], [2, 4], [2, 5], [4, 5]]
private def witness134 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 2), (5, 2), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (1, 1), (3, 3)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 2), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 3), (1, 1)], #v[(1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (3, 2), (1, 1), (1, 1)], #v[(4, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (2, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 3), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1)], #v[(2, 1), (3, 1), (3, 3), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1)]]
private def scaled134 : Vector Nat 10 := #v[0, 0, 43, 48, 43, 130, 7, 7, 50, 50]
private theorem bfs134 : bfsCheck 10 (adjData adj134) (witnessData witness134) = true := Eq.refl true
private theorem scores134 : scoresCheck 10 6 (witnessData witness134) scaled134.toList = true := Eq.refl true
private theorem margin134 : marginCheck 10 (adjData adj134) scaled134.toList = true := Eq.refl true
private def vertices134 : Vector code134.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code134.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code134.extra 5))⟩]
private def edges134 : List (code134.Vertex × code134.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code134.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code134.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code134.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code134.extra 5))⟩, Sum.inl 4)]
private theorem increasing134 : MostafaCompact.increasing (vertices134.toList.map (vertexKey code134)) = true := Eq.refl true
private theorem verticesChecked134 : (letI := codeOrder code134; vertexVector code134.Vertex) = vertices134 :=
  vertexVector_of_increasing code134 vertices134 increasing134
private theorem edgesChecked134 : ((orderedEdges code134) == edges134) = true := Eq.refl true
private theorem adjRaw134 : ((predecessorsFrom code134 vertices134 edges134).toList == adj134.toList) = true := Eq.refl true
private theorem adjChecked134 : (letI := codeOrder code134; indexedPredecessors code134.graph) = adj134 := by
  rw [← predecessorsFrom_eq, verticesChecked134, beq_iff_eq.mp edgesChecked134]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw134)
private theorem checked134 :
    4 * codeD code134 < (Fintype.card code134.Vertex - 6) * codeC code134 :=
  MostafaFinal.strict_of_compact code134 adj134 witness134 scaled134 6
    adjChecked134.symm bfs134 scores134 margin134

private theorem key134 : MostafaFinal.ScoresOn 5 [[64, 321, 561, 561, 577, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code134 [64, 321, 561, 561, 577, 833] (Eq.refl [64, 321, 561, 561, 577, 833]) (by decide) (by decide +kernel) checked134


private def code135 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 1, 2, 0, 1].get⟩
private def adj135 : Vector (List (Fin 10)) 10 := #v[[5], [3], [5, 6, 7], [1, 5], [6, 8, 9], [0, 2, 3, 9], [2, 4], [2, 8], [4, 7], [4, 5]]
private def witness135 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2)], #v[(4, 2), (5, 2), (2, 1), (4, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled135 : Vector Nat 10 := #v[0, 0, 23, 16, 11, 43, 2, 6, 3, 12]
private theorem bfs135 : bfsCheck 10 (adjData adj135) (witnessData witness135) = true := Eq.refl true
private theorem scores135 : scoresCheck 10 2 (witnessData witness135) scaled135.toList = true := Eq.refl true
private theorem margin135 : marginCheck 10 (adjData adj135) scaled135.toList = true := Eq.refl true
private def vertices135 : Vector code135.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code135.extra 5))⟩]
private def edges135 : List (code135.Vertex × code135.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code135.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code135.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code135.extra 5))⟩, Sum.inl 4)]
private theorem increasing135 : MostafaCompact.increasing (vertices135.toList.map (vertexKey code135)) = true := Eq.refl true
private theorem verticesChecked135 : (letI := codeOrder code135; vertexVector code135.Vertex) = vertices135 :=
  vertexVector_of_increasing code135 vertices135 increasing135
private theorem edgesChecked135 : ((orderedEdges code135) == edges135) = true := Eq.refl true
private theorem adjRaw135 : ((predecessorsFrom code135 vertices135 edges135).toList == adj135.toList) = true := Eq.refl true
private theorem adjChecked135 : (letI := codeOrder code135; indexedPredecessors code135.graph) = adj135 := by
  rw [← predecessorsFrom_eq, verticesChecked135, beq_iff_eq.mp edgesChecked135]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw135)
private theorem checked135 :
    4 * codeD code135 < (Fintype.card code135.Vertex - 6) * codeC code135 :=
  MostafaFinal.strict_of_compact code135 adj135 witness135 scaled135 2
    adjChecked135.symm bfs135 scores135 margin135

private theorem key135 : MostafaFinal.ScoresOn 5 [[64, 321, 561, 562, 576, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code135 [64, 321, 561, 562, 576, 833] (Eq.refl [64, 321, 561, 562, 576, 833]) (by decide) (by decide +kernel) checked135


private def code136 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 1, 3, 0, 0].get⟩
private def adj136 : Vector (List (Fin 10)) 10 := #v[[5], [3], [5, 6, 7], [1, 5], [5, 6, 9], [0, 2, 3, 4], [2, 4], [2, 8], [7, 9], [4, 8]]
private def witness136 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 2), (4, 2), (1, 1), (3, 2), (1, 1), (2, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (3, 3), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (5, 2), (2, 1), (4, 2), (2, 1), (3, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled136 : Vector Nat 10 := #v[0, 0, 61, 48, 61, 127, 7, 23, 10, 23]
private theorem bfs136 : bfsCheck 10 (adjData adj136) (witnessData witness136) = true := Eq.refl true
private theorem scores136 : scoresCheck 10 6 (witnessData witness136) scaled136.toList = true := Eq.refl true
private theorem margin136 : marginCheck 10 (adjData adj136) scaled136.toList = true := Eq.refl true
private def vertices136 : Vector code136.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code136.extra 3))⟩]
private def edges136 : List (code136.Vertex × code136.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing136 : MostafaCompact.increasing (vertices136.toList.map (vertexKey code136)) = true := Eq.refl true
private theorem verticesChecked136 : (letI := codeOrder code136; vertexVector code136.Vertex) = vertices136 :=
  vertexVector_of_increasing code136 vertices136 increasing136
private theorem edgesChecked136 : ((orderedEdges code136) == edges136) = true := Eq.refl true
private theorem adjRaw136 : ((predecessorsFrom code136 vertices136 edges136).toList == adj136.toList) = true := Eq.refl true
private theorem adjChecked136 : (letI := codeOrder code136; indexedPredecessors code136.graph) = adj136 := by
  rw [← predecessorsFrom_eq, verticesChecked136, beq_iff_eq.mp edgesChecked136]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw136)
private theorem checked136 :
    4 * codeD code136 < (Fintype.card code136.Vertex - 6) * codeC code136 :=
  MostafaFinal.strict_of_compact code136 adj136 witness136 scaled136 6
    adjChecked136.symm bfs136 scores136 margin136

private theorem key136 : MostafaFinal.ScoresOn 5 [[64, 321, 561, 563, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code136 [64, 321, 561, 563, 576, 832] (Eq.refl [64, 321, 561, 563, 576, 832]) (by decide) (by decide +kernel) checked136


private def code137 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 2, 2, 0, 0].get⟩
private def adj137 : Vector (List (Fin 10)) 10 := #v[[5], [3], [5, 6, 8], [1, 5], [5, 7, 9], [0, 2, 3, 4], [2, 7], [4, 6], [2, 9], [4, 8]]
private def witness137 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled137 : Vector Nat 10 := #v[0, 0, 20, 16, 20, 42, 3, 3, 3, 3]
private theorem bfs137 : bfsCheck 10 (adjData adj137) (witnessData witness137) = true := Eq.refl true
private theorem scores137 : scoresCheck 10 2 (witnessData witness137) scaled137.toList = true := Eq.refl true
private theorem margin137 : marginCheck 10 (adjData adj137) scaled137.toList = true := Eq.refl true
private def vertices137 : Vector code137.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code137.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code137.extra 3))⟩]
private def edges137 : List (code137.Vertex × code137.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code137.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code137.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code137.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code137.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing137 : MostafaCompact.increasing (vertices137.toList.map (vertexKey code137)) = true := Eq.refl true
private theorem verticesChecked137 : (letI := codeOrder code137; vertexVector code137.Vertex) = vertices137 :=
  vertexVector_of_increasing code137 vertices137 increasing137
private theorem edgesChecked137 : ((orderedEdges code137) == edges137) = true := Eq.refl true
private theorem adjRaw137 : ((predecessorsFrom code137 vertices137 edges137).toList == adj137.toList) = true := Eq.refl true
private theorem adjChecked137 : (letI := codeOrder code137; indexedPredecessors code137.graph) = adj137 := by
  rw [← predecessorsFrom_eq, verticesChecked137, beq_iff_eq.mp edgesChecked137]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw137)
private theorem checked137 :
    4 * codeD code137 < (Fintype.card code137.Vertex - 6) * codeC code137 :=
  MostafaFinal.strict_of_compact code137 adj137 witness137 scaled137 2
    adjChecked137.symm bfs137 scores137 margin137

private theorem key137 : MostafaFinal.ScoresOn 5 [[64, 321, 562, 562, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code137 [64, 321, 562, 562, 576, 832] (Eq.refl [64, 321, 562, 562, 576, 832]) (by decide) (by decide +kernel) checked137

def keys : List (List ℕ) := [[64, 320, 561, 561, 577, 834],
  [64, 320, 561, 562, 576, 834],
  [64, 320, 561, 562, 577, 833],
  [64, 320, 561, 563, 576, 833],
  [64, 320, 561, 564, 576, 832],
  [64, 320, 562, 562, 576, 833],
  [64, 320, 562, 563, 576, 832],
  [64, 321, 560, 562, 576, 834],
  [64, 321, 560, 562, 577, 833],
  [64, 321, 560, 563, 576, 833],
  [64, 321, 560, 564, 576, 832],
  [64, 321, 561, 561, 576, 834],
  [64, 321, 561, 561, 577, 833],
  [64, 321, 561, 562, 576, 833],
  [64, 321, 561, 563, 576, 832],
  [64, 321, 562, 562, 576, 832]]

theorem all_strict : MostafaFinal.ScoresOn 5 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key122, MostafaFinal.scoresOn_append.mpr
        ⟨key123, MostafaFinal.scoresOn_append.mpr
          ⟨key124, MostafaFinal.scoresOn_append.mpr
            ⟨key125, MostafaFinal.scoresOn_append.mpr
              ⟨key126, MostafaFinal.scoresOn_append.mpr
                ⟨key127, MostafaFinal.scoresOn_append.mpr
                  ⟨key128, MostafaFinal.scoresOn_append.mpr
                    ⟨key129, MostafaFinal.scoresOn_append.mpr
                      ⟨key130, MostafaFinal.scoresOn_append.mpr
                        ⟨key131, MostafaFinal.scoresOn_append.mpr
                          ⟨key132, MostafaFinal.scoresOn_append.mpr
                            ⟨key133, MostafaFinal.scoresOn_append.mpr
                              ⟨key134, MostafaFinal.scoresOn_append.mpr
                                ⟨key135, MostafaFinal.scoresOn_append.mpr
                                  ⟨key136, key137⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit5At122N16
