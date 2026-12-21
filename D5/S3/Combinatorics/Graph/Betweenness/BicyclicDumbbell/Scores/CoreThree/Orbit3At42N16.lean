/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At42N16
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
namespace Orbit3At42N16

private def code42 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 1, 5].get⟩
private def adj42 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 5], [4, 5, 6, 10], [2, 3], [2, 3], [3, 7], [6, 8], [7, 9], [8, 10], [3, 9]]
private def witness42 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 4), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 4), (6, 4), (5, 4), (3, 2), (4, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled42 : Vector Nat 11 := #v[0, 36, 66, 110, 36, 36, 38, 18, 8, 18, 38]
private theorem bfs42 : bfsCheck 11 (adjData adj42) (witnessData witness42) = true := Eq.refl true
private theorem scores42 : scoresCheck 11 4 (witnessData witness42) scaled42.toList = true := Eq.refl true
private theorem margin42 : marginCheck 11 (adjData adj42) scaled42.toList = true := Eq.refl true
private def vertices42 : Vector code42.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code42.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code42.extra 3))⟩]
private def edges42 : List (code42.Vertex × code42.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code42.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code42.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inl 2)]
private theorem increasing42 : MostafaCompact.increasing (vertices42.toList.map (vertexKey code42)) = true := Eq.refl true
private theorem verticesChecked42 : (letI := codeOrder code42; vertexVector code42.Vertex) = vertices42 :=
  vertexVector_of_increasing code42 vertices42 increasing42
private theorem edgesChecked42 : ((orderedEdges code42) == edges42) = true := Eq.refl true
private theorem adjRaw42 : ((predecessorsFrom code42 vertices42 edges42).toList == adj42.toList) = true := Eq.refl true
private theorem adjChecked42 : (letI := codeOrder code42; indexedPredecessors code42.graph) = adj42 := by
  rw [← predecessorsFrom_eq, verticesChecked42, beq_iff_eq.mp edgesChecked42]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw42)
private theorem checked42 :
    4 * codeD code42 < (Fintype.card code42.Vertex - 6) * codeC code42 :=
  MostafaFinal.strict_of_compact code42 adj42 witness42 scaled42 4
    adjChecked42.symm bfs42 scores42 margin42

private theorem key42 : MostafaFinal.ScoresOn 3 [[17, 289, 289, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code42 [17, 289, 289, 549] (Eq.refl [17, 289, 289, 549]) (by decide) (by decide +kernel) checked42


private def code43 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 2, 4].get⟩
private def adj43 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 5], [4, 6, 7, 10], [2, 3], [2, 6], [3, 5], [3, 8], [7, 9], [8, 10], [3, 9]]
private def witness43 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled43 : Vector Nat 11 := #v[0, 9, 17, 26, 15, 3, 5, 7, 1, 1, 7]
private theorem bfs43 : bfsCheck 11 (adjData adj43) (witnessData witness43) = true := Eq.refl true
private theorem scores43 : scoresCheck 11 1 (witnessData witness43) scaled43.toList = true := Eq.refl true
private theorem margin43 : marginCheck 11 (adjData adj43) scaled43.toList = true := Eq.refl true
private def vertices43 : Vector code43.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code43.extra 3))⟩]
private def edges43 : List (code43.Vertex × code43.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code43.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code43.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code43.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code43.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inl 2)]
private theorem increasing43 : MostafaCompact.increasing (vertices43.toList.map (vertexKey code43)) = true := Eq.refl true
private theorem verticesChecked43 : (letI := codeOrder code43; vertexVector code43.Vertex) = vertices43 :=
  vertexVector_of_increasing code43 vertices43 increasing43
private theorem edgesChecked43 : ((orderedEdges code43) == edges43) = true := Eq.refl true
private theorem adjRaw43 : ((predecessorsFrom code43 vertices43 edges43).toList == adj43.toList) = true := Eq.refl true
private theorem adjChecked43 : (letI := codeOrder code43; indexedPredecessors code43.graph) = adj43 := by
  rw [← predecessorsFrom_eq, verticesChecked43, beq_iff_eq.mp edgesChecked43]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw43)
private theorem checked43 :
    4 * codeD code43 < (Fintype.card code43.Vertex - 6) * codeC code43 :=
  MostafaFinal.strict_of_compact code43 adj43 witness43 scaled43 1
    adjChecked43.symm bfs43 scores43 margin43

private theorem key43 : MostafaFinal.ScoresOn 3 [[17, 289, 290, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code43 [17, 289, 290, 548] (Eq.refl [17, 289, 290, 548]) (by decide) (by decide +kernel) checked43


private def code44 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 3, 3].get⟩
private def adj44 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 5], [4, 7, 8, 10], [2, 3], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [3, 9]]
private def witness44 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (5, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled44 : Vector Nat 11 := #v[0, 36, 78, 98, 62, 20, 18, 26, 16, 2, 16]
private theorem bfs44 : bfsCheck 11 (adjData adj44) (witnessData witness44) = true := Eq.refl true
private theorem scores44 : scoresCheck 11 4 (witnessData witness44) scaled44.toList = true := Eq.refl true
private theorem margin44 : marginCheck 11 (adjData adj44) scaled44.toList = true := Eq.refl true
private def vertices44 : Vector code44.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code44.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code44.extra 3))⟩]
private def edges44 : List (code44.Vertex × code44.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code44.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code44.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code44.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code44.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code44.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inl 2)]
private theorem increasing44 : MostafaCompact.increasing (vertices44.toList.map (vertexKey code44)) = true := Eq.refl true
private theorem verticesChecked44 : (letI := codeOrder code44; vertexVector code44.Vertex) = vertices44 :=
  vertexVector_of_increasing code44 vertices44 increasing44
private theorem edgesChecked44 : ((orderedEdges code44) == edges44) = true := Eq.refl true
private theorem adjRaw44 : ((predecessorsFrom code44 vertices44 edges44).toList == adj44.toList) = true := Eq.refl true
private theorem adjChecked44 : (letI := codeOrder code44; indexedPredecessors code44.graph) = adj44 := by
  rw [← predecessorsFrom_eq, verticesChecked44, beq_iff_eq.mp edgesChecked44]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw44)
private theorem checked44 :
    4 * codeD code44 < (Fintype.card code44.Vertex - 6) * codeC code44 :=
  MostafaFinal.strict_of_compact code44 adj44 witness44 scaled44 4
    adjChecked44.symm bfs44 scores44 margin44

private theorem key44 : MostafaFinal.ScoresOn 3 [[17, 289, 291, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code44 [17, 289, 291, 547] (Eq.refl [17, 289, 291, 547]) (by decide) (by decide +kernel) checked44


private def code45 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 2, 2, 3].get⟩
private def adj45 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [5, 7, 8, 10], [2, 5], [3, 4], [2, 7], [3, 6], [3, 9], [8, 10], [3, 9]]
private def witness45 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (6, 2), (7, 4), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 4), (6, 4), (5, 4), (2, 2), (4, 2), (3, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled45 : Vector Nat 11 := #v[0, 36, 72, 94, 38, 42, 38, 42, 16, 2, 16]
private theorem bfs45 : bfsCheck 11 (adjData adj45) (witnessData witness45) = true := Eq.refl true
private theorem scores45 : scoresCheck 11 4 (witnessData witness45) scaled45.toList = true := Eq.refl true
private theorem margin45 : marginCheck 11 (adjData adj45) scaled45.toList = true := Eq.refl true
private def vertices45 : Vector code45.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code45.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code45.extra 3))⟩]
private def edges45 : List (code45.Vertex × code45.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code45.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code45.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code45.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code45.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code45.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code45.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code45.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inl 2)]
private theorem increasing45 : MostafaCompact.increasing (vertices45.toList.map (vertexKey code45)) = true := Eq.refl true
private theorem verticesChecked45 : (letI := codeOrder code45; vertexVector code45.Vertex) = vertices45 :=
  vertexVector_of_increasing code45 vertices45 increasing45
private theorem edgesChecked45 : ((orderedEdges code45) == edges45) = true := Eq.refl true
private theorem adjRaw45 : ((predecessorsFrom code45 vertices45 edges45).toList == adj45.toList) = true := Eq.refl true
private theorem adjChecked45 : (letI := codeOrder code45; indexedPredecessors code45.graph) = adj45 := by
  rw [← predecessorsFrom_eq, verticesChecked45, beq_iff_eq.mp edgesChecked45]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw45)
private theorem checked45 :
    4 * codeD code45 < (Fintype.card code45.Vertex - 6) * codeC code45 :=
  MostafaFinal.strict_of_compact code45 adj45 witness45 scaled45 4
    adjChecked45.symm bfs45 scores45 margin45

private theorem key45 : MostafaFinal.ScoresOn 3 [[17, 290, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code45 [17, 290, 290, 547] (Eq.refl [17, 290, 290, 547]) (by decide) (by decide +kernel) checked45


private def code46 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 1, 5].get⟩
private def adj46 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6, 10], [2, 4], [4, 7], [6, 8], [7, 9], [8, 10], [4, 9]]
private def witness46 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled46 : Vector Nat 11 := #v[0, 18, 42, 32, 54, 0, 19, 9, 4, 9, 19]
private theorem bfs46 : bfsCheck 11 (adjData adj46) (witnessData witness46) = true := Eq.refl true
private theorem scores46 : scoresCheck 11 2 (witnessData witness46) scaled46.toList = true := Eq.refl true
private theorem margin46 : marginCheck 11 (adjData adj46) scaled46.toList = true := Eq.refl true
private def vertices46 : Vector code46.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code46.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code46.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code46.extra 3))⟩]
private def edges46 : List (code46.Vertex × code46.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code46.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code46.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code46.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code46.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inl 2)]
private theorem increasing46 : MostafaCompact.increasing (vertices46.toList.map (vertexKey code46)) = true := Eq.refl true
private theorem verticesChecked46 : (letI := codeOrder code46; vertexVector code46.Vertex) = vertices46 :=
  vertexVector_of_increasing code46 vertices46 increasing46
private theorem edgesChecked46 : ((orderedEdges code46) == edges46) = true := Eq.refl true
private theorem adjRaw46 : ((predecessorsFrom code46 vertices46 edges46).toList == adj46.toList) = true := Eq.refl true
private theorem adjChecked46 : (letI := codeOrder code46; indexedPredecessors code46.graph) = adj46 := by
  rw [← predecessorsFrom_eq, verticesChecked46, beq_iff_eq.mp edgesChecked46]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw46)
private theorem checked46 :
    4 * codeD code46 < (Fintype.card code46.Vertex - 6) * codeC code46 :=
  MostafaFinal.strict_of_compact code46 adj46 witness46 scaled46 2
    adjChecked46.symm bfs46 scores46 margin46

private theorem key46 : MostafaFinal.ScoresOn 3 [[18, 288, 289, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code46 [18, 288, 289, 549] (Eq.refl [18, 288, 289, 549]) (by decide) (by decide +kernel) checked46


private def code47 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 2, 4].get⟩
private def adj47 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7, 10], [2, 6], [4, 5], [4, 8], [7, 9], [8, 10], [4, 9]]
private def witness47 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled47 : Vector Nat 11 := #v[0, 18, 47, 32, 54, 4, 5, 14, 2, 2, 14]
private theorem bfs47 : bfsCheck 11 (adjData adj47) (witnessData witness47) = true := Eq.refl true
private theorem scores47 : scoresCheck 11 2 (witnessData witness47) scaled47.toList = true := Eq.refl true
private theorem margin47 : marginCheck 11 (adjData adj47) scaled47.toList = true := Eq.refl true
private def vertices47 : Vector code47.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code47.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code47.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code47.extra 3))⟩]
private def edges47 : List (code47.Vertex × code47.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code47.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code47.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code47.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code47.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code47.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inl 2)]
private theorem increasing47 : MostafaCompact.increasing (vertices47.toList.map (vertexKey code47)) = true := Eq.refl true
private theorem verticesChecked47 : (letI := codeOrder code47; vertexVector code47.Vertex) = vertices47 :=
  vertexVector_of_increasing code47 vertices47 increasing47
private theorem edgesChecked47 : ((orderedEdges code47) == edges47) = true := Eq.refl true
private theorem adjRaw47 : ((predecessorsFrom code47 vertices47 edges47).toList == adj47.toList) = true := Eq.refl true
private theorem adjChecked47 : (letI := codeOrder code47; indexedPredecessors code47.graph) = adj47 := by
  rw [← predecessorsFrom_eq, verticesChecked47, beq_iff_eq.mp edgesChecked47]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw47)
private theorem checked47 :
    4 * codeD code47 < (Fintype.card code47.Vertex - 6) * codeC code47 :=
  MostafaFinal.strict_of_compact code47 adj47 witness47 scaled47 2
    adjChecked47.symm bfs47 scores47 margin47

private theorem key47 : MostafaFinal.ScoresOn 3 [[18, 288, 290, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code47 [18, 288, 290, 548] (Eq.refl [18, 288, 290, 548]) (by decide) (by decide +kernel) checked47


private def code48 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 3, 3].get⟩
private def adj48 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 7, 8, 10], [2, 6], [5, 7], [4, 6], [4, 9], [8, 10], [4, 9]]
private def witness48 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled48 : Vector Nat 11 := #v[0, 18, 50, 32, 51, 8, 2, 8, 8, 1, 8]
private theorem bfs48 : bfsCheck 11 (adjData adj48) (witnessData witness48) = true := Eq.refl true
private theorem scores48 : scoresCheck 11 2 (witnessData witness48) scaled48.toList = true := Eq.refl true
private theorem margin48 : marginCheck 11 (adjData adj48) scaled48.toList = true := Eq.refl true
private def vertices48 : Vector code48.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code48.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code48.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩]
private def edges48 : List (code48.Vertex × code48.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code48.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code48.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code48.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code48.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code48.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code48.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inl 2)]
private theorem increasing48 : MostafaCompact.increasing (vertices48.toList.map (vertexKey code48)) = true := Eq.refl true
private theorem verticesChecked48 : (letI := codeOrder code48; vertexVector code48.Vertex) = vertices48 :=
  vertexVector_of_increasing code48 vertices48 increasing48
private theorem edgesChecked48 : ((orderedEdges code48) == edges48) = true := Eq.refl true
private theorem adjRaw48 : ((predecessorsFrom code48 vertices48 edges48).toList == adj48.toList) = true := Eq.refl true
private theorem adjChecked48 : (letI := codeOrder code48; indexedPredecessors code48.graph) = adj48 := by
  rw [← predecessorsFrom_eq, verticesChecked48, beq_iff_eq.mp edgesChecked48]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw48)
private theorem checked48 :
    4 * codeD code48 < (Fintype.card code48.Vertex - 6) * codeC code48 :=
  MostafaFinal.strict_of_compact code48 adj48 witness48 scaled48 2
    adjChecked48.symm bfs48 scores48 margin48

private theorem key48 : MostafaFinal.ScoresOn 3 [[18, 288, 291, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code48 [18, 288, 291, 547] (Eq.refl [18, 288, 291, 547]) (by decide) (by decide +kernel) checked48


private def code49 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 1, 4].get⟩
private def adj49 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 6, 7, 10], [2, 4], [2, 4], [4, 8], [7, 9], [8, 10], [4, 9]]
private def witness49 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (4, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled49 : Vector Nat 11 := #v[0, 18, 43, 32, 51, 20, 20, 14, 2, 2, 14]
private theorem bfs49 : bfsCheck 11 (adjData adj49) (witnessData witness49) = true := Eq.refl true
private theorem scores49 : scoresCheck 11 2 (witnessData witness49) scaled49.toList = true := Eq.refl true
private theorem margin49 : marginCheck 11 (adjData adj49) scaled49.toList = true := Eq.refl true
private def vertices49 : Vector code49.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code49.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code49.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩]
private def edges49 : List (code49.Vertex × code49.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code49.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code49.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code49.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code49.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inl 2)]
private theorem increasing49 : MostafaCompact.increasing (vertices49.toList.map (vertexKey code49)) = true := Eq.refl true
private theorem verticesChecked49 : (letI := codeOrder code49; vertexVector code49.Vertex) = vertices49 :=
  vertexVector_of_increasing code49 vertices49 increasing49
private theorem edgesChecked49 : ((orderedEdges code49) == edges49) = true := Eq.refl true
private theorem adjRaw49 : ((predecessorsFrom code49 vertices49 edges49).toList == adj49.toList) = true := Eq.refl true
private theorem adjChecked49 : (letI := codeOrder code49; indexedPredecessors code49.graph) = adj49 := by
  rw [← predecessorsFrom_eq, verticesChecked49, beq_iff_eq.mp edgesChecked49]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw49)
private theorem checked49 :
    4 * codeD code49 < (Fintype.card code49.Vertex - 6) * codeC code49 :=
  MostafaFinal.strict_of_compact code49 adj49 witness49 scaled49 2
    adjChecked49.symm bfs49 scores49 margin49

private theorem key49 : MostafaFinal.ScoresOn 3 [[18, 289, 289, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code49 [18, 289, 289, 548] (Eq.refl [18, 289, 289, 548]) (by decide) (by decide +kernel) checked49


private def code50 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 2, 3].get⟩
private def adj50 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 7, 8, 10], [2, 4], [2, 7], [4, 6], [4, 9], [8, 10], [4, 9]]
private def witness50 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled50 : Vector Nat 11 := #v[0, 18, 44, 32, 45, 32, 8, 8, 8, 1, 8]
private theorem bfs50 : bfsCheck 11 (adjData adj50) (witnessData witness50) = true := Eq.refl true
private theorem scores50 : scoresCheck 11 2 (witnessData witness50) scaled50.toList = true := Eq.refl true
private theorem margin50 : marginCheck 11 (adjData adj50) scaled50.toList = true := Eq.refl true
private def vertices50 : Vector code50.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code50.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code50.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code50.extra 3))⟩]
private def edges50 : List (code50.Vertex × code50.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code50.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code50.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code50.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code50.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code50.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code50.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inl 2)]
private theorem increasing50 : MostafaCompact.increasing (vertices50.toList.map (vertexKey code50)) = true := Eq.refl true
private theorem verticesChecked50 : (letI := codeOrder code50; vertexVector code50.Vertex) = vertices50 :=
  vertexVector_of_increasing code50 vertices50 increasing50
private theorem edgesChecked50 : ((orderedEdges code50) == edges50) = true := Eq.refl true
private theorem adjRaw50 : ((predecessorsFrom code50 vertices50 edges50).toList == adj50.toList) = true := Eq.refl true
private theorem adjChecked50 : (letI := codeOrder code50; indexedPredecessors code50.graph) = adj50 := by
  rw [← predecessorsFrom_eq, verticesChecked50, beq_iff_eq.mp edgesChecked50]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw50)
private theorem checked50 :
    4 * codeD code50 < (Fintype.card code50.Vertex - 6) * codeC code50 :=
  MostafaFinal.strict_of_compact code50 adj50 witness50 scaled50 2
    adjChecked50.symm bfs50 scores50 margin50

private theorem key50 : MostafaFinal.ScoresOn 3 [[18, 289, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code50 [18, 289, 290, 547] (Eq.refl [18, 289, 290, 547]) (by decide) (by decide +kernel) checked50


private def code51 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 1, 4].get⟩
private def adj51 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 6, 7, 10], [2, 3], [2, 4], [4, 8], [7, 9], [8, 10], [4, 9]]
private def witness51 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled51 : Vector Nat 11 := #v[0, 9, 24, 16, 25, 21, 0, 7, 1, 1, 7]
private theorem bfs51 : bfsCheck 11 (adjData adj51) (witnessData witness51) = true := Eq.refl true
private theorem scores51 : scoresCheck 11 1 (witnessData witness51) scaled51.toList = true := Eq.refl true
private theorem margin51 : marginCheck 11 (adjData adj51) scaled51.toList = true := Eq.refl true
private def vertices51 : Vector code51.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code51.extra 3))⟩]
private def edges51 : List (code51.Vertex × code51.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code51.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code51.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code51.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inl 2)]
private theorem increasing51 : MostafaCompact.increasing (vertices51.toList.map (vertexKey code51)) = true := Eq.refl true
private theorem verticesChecked51 : (letI := codeOrder code51; vertexVector code51.Vertex) = vertices51 :=
  vertexVector_of_increasing code51 vertices51 increasing51
private theorem edgesChecked51 : ((orderedEdges code51) == edges51) = true := Eq.refl true
private theorem adjRaw51 : ((predecessorsFrom code51 vertices51 edges51).toList == adj51.toList) = true := Eq.refl true
private theorem adjChecked51 : (letI := codeOrder code51; indexedPredecessors code51.graph) = adj51 := by
  rw [← predecessorsFrom_eq, verticesChecked51, beq_iff_eq.mp edgesChecked51]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw51)
private theorem checked51 :
    4 * codeD code51 < (Fintype.card code51.Vertex - 6) * codeC code51 :=
  MostafaFinal.strict_of_compact code51 adj51 witness51 scaled51 1
    adjChecked51.symm bfs51 scores51 margin51

private theorem key51 : MostafaFinal.ScoresOn 3 [[19, 288, 289, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code51 [19, 288, 289, 548] (Eq.refl [19, 288, 289, 548]) (by decide) (by decide +kernel) checked51


private def code52 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 2, 3].get⟩
private def adj52 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 7, 8, 10], [2, 3], [2, 7], [4, 6], [4, 9], [8, 10], [4, 9]]
private def witness52 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (4, 4), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled52 : Vector Nat 11 := #v[0, 36, 104, 64, 96, 84, 10, 8, 16, 2, 16]
private theorem bfs52 : bfsCheck 11 (adjData adj52) (witnessData witness52) = true := Eq.refl true
private theorem scores52 : scoresCheck 11 4 (witnessData witness52) scaled52.toList = true := Eq.refl true
private theorem margin52 : marginCheck 11 (adjData adj52) scaled52.toList = true := Eq.refl true
private def vertices52 : Vector code52.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code52.extra 3))⟩]
private def edges52 : List (code52.Vertex × code52.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code52.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code52.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code52.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inl 2)]
private theorem increasing52 : MostafaCompact.increasing (vertices52.toList.map (vertexKey code52)) = true := Eq.refl true
private theorem verticesChecked52 : (letI := codeOrder code52; vertexVector code52.Vertex) = vertices52 :=
  vertexVector_of_increasing code52 vertices52 increasing52
private theorem edgesChecked52 : ((orderedEdges code52) == edges52) = true := Eq.refl true
private theorem adjRaw52 : ((predecessorsFrom code52 vertices52 edges52).toList == adj52.toList) = true := Eq.refl true
private theorem adjChecked52 : (letI := codeOrder code52; indexedPredecessors code52.graph) = adj52 := by
  rw [← predecessorsFrom_eq, verticesChecked52, beq_iff_eq.mp edgesChecked52]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw52)
private theorem checked52 :
    4 * codeD code52 < (Fintype.card code52.Vertex - 6) * codeC code52 :=
  MostafaFinal.strict_of_compact code52 adj52 witness52 scaled52 4
    adjChecked52.symm bfs52 scores52 margin52

private theorem key52 : MostafaFinal.ScoresOn 3 [[19, 288, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code52 [19, 288, 290, 547] (Eq.refl [19, 288, 290, 547]) (by decide) (by decide +kernel) checked52


private def code53 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 1, 1, 3].get⟩
private def adj53 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 6, 7], [1, 6], [5, 7, 8, 10], [2, 4], [2, 3], [2, 4], [4, 9], [8, 10], [4, 9]]
private def witness53 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (5, 1), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (4, 1), (6, 2), (7, 4), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (4, 4), (6, 4), (2, 2), (3, 2), (5, 4), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled53 : Vector Nat 11 := #v[0, 36, 98, 64, 88, 40, 84, 40, 16, 2, 16]
private theorem bfs53 : bfsCheck 11 (adjData adj53) (witnessData witness53) = true := Eq.refl true
private theorem scores53 : scoresCheck 11 4 (witnessData witness53) scaled53.toList = true := Eq.refl true
private theorem margin53 : marginCheck 11 (adjData adj53) scaled53.toList = true := Eq.refl true
private def vertices53 : Vector code53.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩]
private def edges53 : List (code53.Vertex × code53.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code53.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code53.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code53.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inl 2)]
private theorem increasing53 : MostafaCompact.increasing (vertices53.toList.map (vertexKey code53)) = true := Eq.refl true
private theorem verticesChecked53 : (letI := codeOrder code53; vertexVector code53.Vertex) = vertices53 :=
  vertexVector_of_increasing code53 vertices53 increasing53
private theorem edgesChecked53 : ((orderedEdges code53) == edges53) = true := Eq.refl true
private theorem adjRaw53 : ((predecessorsFrom code53 vertices53 edges53).toList == adj53.toList) = true := Eq.refl true
private theorem adjChecked53 : (letI := codeOrder code53; indexedPredecessors code53.graph) = adj53 := by
  rw [← predecessorsFrom_eq, verticesChecked53, beq_iff_eq.mp edgesChecked53]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw53)
private theorem checked53 :
    4 * codeD code53 < (Fintype.card code53.Vertex - 6) * codeC code53 :=
  MostafaFinal.strict_of_compact code53 adj53 witness53 scaled53 4
    adjChecked53.symm bfs53 scores53 margin53

private theorem key53 : MostafaFinal.ScoresOn 3 [[19, 289, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code53 [19, 289, 289, 547] (Eq.refl [19, 289, 289, 547]) (by decide) (by decide +kernel) checked53


private def code54 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[4, 0, 1, 3].get⟩
private def adj54 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 5], [2, 6, 8, 10], [3, 7], [2, 4], [2, 5], [4, 9], [8, 10], [4, 9]]
private def witness54 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (5, 2), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled54 : Vector Nat 11 := #v[0, 18, 50, 32, 43, 42, 0, 48, 8, 1, 8]
private theorem bfs54 : bfsCheck 11 (adjData adj54) (witnessData witness54) = true := Eq.refl true
private theorem scores54 : scoresCheck 11 2 (witnessData witness54) scaled54.toList = true := Eq.refl true
private theorem margin54 : marginCheck 11 (adjData adj54) scaled54.toList = true := Eq.refl true
private def vertices54 : Vector code54.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code54.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code54.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code54.extra 3))⟩]
private def edges54 : List (code54.Vertex × code54.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code54.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code54.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code54.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code54.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code54.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code54.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code54.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code54.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code54.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code54.extra 3))⟩, Sum.inl 2)]
private theorem increasing54 : MostafaCompact.increasing (vertices54.toList.map (vertexKey code54)) = true := Eq.refl true
private theorem verticesChecked54 : (letI := codeOrder code54; vertexVector code54.Vertex) = vertices54 :=
  vertexVector_of_increasing code54 vertices54 increasing54
private theorem edgesChecked54 : ((orderedEdges code54) == edges54) = true := Eq.refl true
private theorem adjRaw54 : ((predecessorsFrom code54 vertices54 edges54).toList == adj54.toList) = true := Eq.refl true
private theorem adjChecked54 : (letI := codeOrder code54; indexedPredecessors code54.graph) = adj54 := by
  rw [← predecessorsFrom_eq, verticesChecked54, beq_iff_eq.mp edgesChecked54]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw54)
private theorem checked54 :
    4 * codeD code54 < (Fintype.card code54.Vertex - 6) * codeC code54 :=
  MostafaFinal.strict_of_compact code54 adj54 witness54 scaled54 2
    adjChecked54.symm bfs54 scores54 margin54

private theorem key54 : MostafaFinal.ScoresOn 3 [[20, 288, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code54 [20, 288, 289, 547] (Eq.refl [20, 288, 289, 547]) (by decide) (by decide +kernel) checked54


private def code55 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 2, 7].get⟩
private def adj55 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 5, 11], [1, 4], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness55 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2), (3, 2)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (6, 4), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled55 : Vector Nat 12 := #v[0, 56, 134, 4, 16, 58, 42, 26, 18, 26, 42, 58]
private theorem bfs55 : bfsCheck 12 (adjData adj55) (witnessData witness55) = true := Eq.refl true
private theorem scores55 : scoresCheck 12 4 (witnessData witness55) scaled55.toList = true := Eq.refl true
private theorem margin55 : marginCheck 12 (adjData adj55) scaled55.toList = true := Eq.refl true
private def vertices55 : Vector code55.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code55.extra 3))⟩]
private def edges55 : List (code55.Vertex × code55.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inl 2)]
private theorem increasing55 : MostafaCompact.increasing (vertices55.toList.map (vertexKey code55)) = true := Eq.refl true
private theorem verticesChecked55 : (letI := codeOrder code55; vertexVector code55.Vertex) = vertices55 :=
  vertexVector_of_increasing code55 vertices55 increasing55
private theorem edgesChecked55 : ((orderedEdges code55) == edges55) = true := Eq.refl true
private theorem adjRaw55 : ((predecessorsFrom code55 vertices55 edges55).toList == adj55.toList) = true := Eq.refl true
private theorem adjChecked55 : (letI := codeOrder code55; indexedPredecessors code55.graph) = adj55 := by
  rw [← predecessorsFrom_eq, verticesChecked55, beq_iff_eq.mp edgesChecked55]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw55)
private theorem checked55 :
    4 * codeD code55 < (Fintype.card code55.Vertex - 6) * codeC code55 :=
  MostafaFinal.strict_of_compact code55 adj55 witness55 scaled55 4
    adjChecked55.symm bfs55 scores55 margin55

private theorem key55 : MostafaFinal.ScoresOn 3 [[16, 288, 290, 551]] :=
  MostafaFinal.scoresOn_singleton_of_serial code55 [16, 288, 290, 551] (Eq.refl [16, 288, 290, 551]) (by decide) (by decide +kernel) checked55


private def code56 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 3, 6].get⟩
private def adj56 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 5, 6, 11], [1, 4], [3, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness56 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled56 : Vector Nat 12 := #v[0, 17, 35, 2, 1, 7, 13, 8, 3, 3, 8, 13]
private theorem bfs56 : bfsCheck 12 (adjData adj56) (witnessData witness56) = true := Eq.refl true
private theorem scores56 : scoresCheck 12 1 (witnessData witness56) scaled56.toList = true := Eq.refl true
private theorem margin56 : marginCheck 12 (adjData adj56) scaled56.toList = true := Eq.refl true
private def vertices56 : Vector code56.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code56.extra 3))⟩]
private def edges56 : List (code56.Vertex × code56.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inl 2)]
private theorem increasing56 : MostafaCompact.increasing (vertices56.toList.map (vertexKey code56)) = true := Eq.refl true
private theorem verticesChecked56 : (letI := codeOrder code56; vertexVector code56.Vertex) = vertices56 :=
  vertexVector_of_increasing code56 vertices56 increasing56
private theorem edgesChecked56 : ((orderedEdges code56) == edges56) = true := Eq.refl true
private theorem adjRaw56 : ((predecessorsFrom code56 vertices56 edges56).toList == adj56.toList) = true := Eq.refl true
private theorem adjChecked56 : (letI := codeOrder code56; indexedPredecessors code56.graph) = adj56 := by
  rw [← predecessorsFrom_eq, verticesChecked56, beq_iff_eq.mp edgesChecked56]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw56)
private theorem checked56 :
    4 * codeD code56 < (Fintype.card code56.Vertex - 6) * codeC code56 :=
  MostafaFinal.strict_of_compact code56 adj56 witness56 scaled56 1
    adjChecked56.symm bfs56 scores56 margin56

private theorem key56 : MostafaFinal.ScoresOn 3 [[16, 288, 291, 550]] :=
  MostafaFinal.scoresOn_singleton_of_serial code56 [16, 288, 291, 550] (Eq.refl [16, 288, 291, 550]) (by decide) (by decide +kernel) checked56


private def code57 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 4, 5].get⟩
private def adj57 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 6, 7, 11], [1, 4], [3, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness57 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (5, 2), (6, 4), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled57 : Vector Nat 12 := #v[0, 78, 142, 24, 10, 18, 40, 44, 20, 8, 20, 44]
private theorem bfs57 : bfsCheck 12 (adjData adj57) (witnessData witness57) = true := Eq.refl true
private theorem scores57 : scoresCheck 12 4 (witnessData witness57) scaled57.toList = true := Eq.refl true
private theorem margin57 : marginCheck 12 (adjData adj57) scaled57.toList = true := Eq.refl true
private def vertices57 : Vector code57.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code57.extra 3))⟩]
private def edges57 : List (code57.Vertex × code57.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inl 2)]
private theorem increasing57 : MostafaCompact.increasing (vertices57.toList.map (vertexKey code57)) = true := Eq.refl true
private theorem verticesChecked57 : (letI := codeOrder code57; vertexVector code57.Vertex) = vertices57 :=
  vertexVector_of_increasing code57 vertices57 increasing57
private theorem edgesChecked57 : ((orderedEdges code57) == edges57) = true := Eq.refl true
private theorem adjRaw57 : ((predecessorsFrom code57 vertices57 edges57).toList == adj57.toList) = true := Eq.refl true
private theorem adjChecked57 : (letI := codeOrder code57; indexedPredecessors code57.graph) = adj57 := by
  rw [← predecessorsFrom_eq, verticesChecked57, beq_iff_eq.mp edgesChecked57]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw57)
private theorem checked57 :
    4 * codeD code57 < (Fintype.card code57.Vertex - 6) * codeC code57 :=
  MostafaFinal.strict_of_compact code57 adj57 witness57 scaled57 4
    adjChecked57.symm bfs57 scores57 margin57

private theorem key57 : MostafaFinal.ScoresOn 3 [[16, 288, 292, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code57 [16, 288, 292, 549] (Eq.refl [16, 288, 292, 549]) (by decide) (by decide +kernel) checked57

def keys : List (List ℕ) := [[17, 289, 289, 549],
  [17, 289, 290, 548],
  [17, 289, 291, 547],
  [17, 290, 290, 547],
  [18, 288, 289, 549],
  [18, 288, 290, 548],
  [18, 288, 291, 547],
  [18, 289, 289, 548],
  [18, 289, 290, 547],
  [19, 288, 289, 548],
  [19, 288, 290, 547],
  [19, 289, 289, 547],
  [20, 288, 289, 547],
  [16, 288, 290, 551],
  [16, 288, 291, 550],
  [16, 288, 292, 549]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key42, MostafaFinal.scoresOn_append.mpr
        ⟨key43, MostafaFinal.scoresOn_append.mpr
          ⟨key44, MostafaFinal.scoresOn_append.mpr
            ⟨key45, MostafaFinal.scoresOn_append.mpr
              ⟨key46, MostafaFinal.scoresOn_append.mpr
                ⟨key47, MostafaFinal.scoresOn_append.mpr
                  ⟨key48, MostafaFinal.scoresOn_append.mpr
                    ⟨key49, MostafaFinal.scoresOn_append.mpr
                      ⟨key50, MostafaFinal.scoresOn_append.mpr
                        ⟨key51, MostafaFinal.scoresOn_append.mpr
                          ⟨key52, MostafaFinal.scoresOn_append.mpr
                            ⟨key53, MostafaFinal.scoresOn_append.mpr
                              ⟨key54, MostafaFinal.scoresOn_append.mpr
                                ⟨key55, MostafaFinal.scoresOn_append.mpr
                                  ⟨key56, key57⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At42N16
