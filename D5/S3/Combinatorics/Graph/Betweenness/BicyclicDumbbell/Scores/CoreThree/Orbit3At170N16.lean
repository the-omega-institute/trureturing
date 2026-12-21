/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At170N16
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
namespace Orbit3At170N16

private def code170 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 1, 3].get⟩
private def adj170 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 7, 8, 10], [2, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [3, 9]]
private def witness170 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (4, 2), (2, 2), (5, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled170 : Vector Nat 11 := #v[0, 36, 86, 126, 16, 2, 16, 96, 16, 2, 16]
private theorem bfs170 : bfsCheck 11 (adjData adj170) (witnessData witness170) = true := Eq.refl true
private theorem scores170 : scoresCheck 11 4 (witnessData witness170) scaled170.toList = true := Eq.refl true
private theorem margin170 : marginCheck 11 (adjData adj170) scaled170.toList = true := Eq.refl true
private def vertices170 : Vector code170.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code170.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code170.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code170.extra 3))⟩]
private def edges170 : List (code170.Vertex × code170.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code170.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code170.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code170.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code170.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code170.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code170.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code170.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code170.extra 3))⟩, Sum.inl 2)]
private theorem increasing170 : MostafaCompact.increasing (vertices170.toList.map (vertexKey code170)) = true := Eq.refl true
private theorem verticesChecked170 : (letI := codeOrder code170; vertexVector code170.Vertex) = vertices170 :=
  vertexVector_of_increasing code170 vertices170 increasing170
private theorem edgesChecked170 : ((orderedEdges code170) == edges170) = true := Eq.refl true
private theorem adjRaw170 : ((predecessorsFrom code170 vertices170 edges170).toList == adj170.toList) = true := Eq.refl true
private theorem adjChecked170 : (letI := codeOrder code170; indexedPredecessors code170.graph) = adj170 := by
  rw [← predecessorsFrom_eq, verticesChecked170, beq_iff_eq.mp edgesChecked170]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw170)
private theorem checked170 :
    4 * codeD code170 < (Fintype.card code170.Vertex - 6) * codeC code170 :=
  MostafaFinal.strict_of_compact code170 adj170 witness170 scaled170 4
    adjChecked170.symm bfs170 scores170 margin170

private theorem key170 : MostafaFinal.ScoresOn 3 [[33, 275, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code170 [33, 275, 289, 547] (Eq.refl [33, 275, 289, 547]) (by decide) (by decide +kernel) checked170


private def code171 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 4, 0, 3].get⟩
private def adj171 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 8, 10], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [3, 9]]
private def witness171 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled171 : Vector Nat 11 := #v[0, 18, 50, 63, 14, 2, 2, 14, 8, 1, 8]
private theorem bfs171 : bfsCheck 11 (adjData adj171) (witnessData witness171) = true := Eq.refl true
private theorem scores171 : scoresCheck 11 2 (witnessData witness171) scaled171.toList = true := Eq.refl true
private theorem margin171 : marginCheck 11 (adjData adj171) scaled171.toList = true := Eq.refl true
private def vertices171 : Vector code171.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code171.extra 3))⟩]
private def edges171 : List (code171.Vertex × code171.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code171.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code171.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code171.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code171.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code171.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inl 2)]
private theorem increasing171 : MostafaCompact.increasing (vertices171.toList.map (vertexKey code171)) = true := Eq.refl true
private theorem verticesChecked171 : (letI := codeOrder code171; vertexVector code171.Vertex) = vertices171 :=
  vertexVector_of_increasing code171 vertices171 increasing171
private theorem edgesChecked171 : ((orderedEdges code171) == edges171) = true := Eq.refl true
private theorem adjRaw171 : ((predecessorsFrom code171 vertices171 edges171).toList == adj171.toList) = true := Eq.refl true
private theorem adjChecked171 : (letI := codeOrder code171; indexedPredecessors code171.graph) = adj171 := by
  rw [← predecessorsFrom_eq, verticesChecked171, beq_iff_eq.mp edgesChecked171]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw171)
private theorem checked171 :
    4 * codeD code171 < (Fintype.card code171.Vertex - 6) * codeC code171 :=
  MostafaFinal.strict_of_compact code171 adj171 witness171 scaled171 2
    adjChecked171.symm bfs171 scores171 margin171

private theorem key171 : MostafaFinal.ScoresOn 3 [[33, 276, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code171 [33, 276, 288, 547] (Eq.refl [33, 276, 288, 547]) (by decide) (by decide +kernel) checked171


private def code172 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 0, 3].get⟩
private def adj172 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 8, 10], [2, 6], [5, 7], [2, 6], [4, 9], [8, 10], [4, 9]]
private def witness172 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (5, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled172 : Vector Nat 11 := #v[0, 36, 86, 64, 134, 16, 2, 16, 16, 2, 16]
private theorem bfs172 : bfsCheck 11 (adjData adj172) (witnessData witness172) = true := Eq.refl true
private theorem scores172 : scoresCheck 11 4 (witnessData witness172) scaled172.toList = true := Eq.refl true
private theorem margin172 : marginCheck 11 (adjData adj172) scaled172.toList = true := Eq.refl true
private def vertices172 : Vector code172.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code172.extra 3))⟩]
private def edges172 : List (code172.Vertex × code172.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code172.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code172.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inl 2)]
private theorem increasing172 : MostafaCompact.increasing (vertices172.toList.map (vertexKey code172)) = true := Eq.refl true
private theorem verticesChecked172 : (letI := codeOrder code172; vertexVector code172.Vertex) = vertices172 :=
  vertexVector_of_increasing code172 vertices172 increasing172
private theorem edgesChecked172 : ((orderedEdges code172) == edges172) = true := Eq.refl true
private theorem adjRaw172 : ((predecessorsFrom code172 vertices172 edges172).toList == adj172.toList) = true := Eq.refl true
private theorem adjChecked172 : (letI := codeOrder code172; indexedPredecessors code172.graph) = adj172 := by
  rw [← predecessorsFrom_eq, verticesChecked172, beq_iff_eq.mp edgesChecked172]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw172)
private theorem checked172 :
    4 * codeD code172 < (Fintype.card code172.Vertex - 6) * codeC code172 :=
  MostafaFinal.strict_of_compact code172 adj172 witness172 scaled172 4
    adjChecked172.symm bfs172 scores172 margin172

private theorem key172 : MostafaFinal.ScoresOn 3 [[34, 275, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code172 [34, 275, 288, 547] (Eq.refl [34, 275, 288, 547]) (by decide) (by decide +kernel) checked172


private def code173 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 0, 6].get⟩
private def adj173 : Vector (List (Fin 12)) 12 := #v[[2], [2, 3, 5], [0, 1, 6, 11], [1, 4], [3, 5], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness173 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled173 : Vector Nat 12 := #v[0, 49, 74, 9, 1, 9, 26, 16, 6, 6, 16, 26]
private theorem bfs173 : bfsCheck 12 (adjData adj173) (witnessData witness173) = true := Eq.refl true
private theorem scores173 : scoresCheck 12 2 (witnessData witness173) scaled173.toList = true := Eq.refl true
private theorem margin173 : marginCheck 12 (adjData adj173) scaled173.toList = true := Eq.refl true
private def vertices173 : Vector code173.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code173.extra 3))⟩]
private def edges173 : List (code173.Vertex × code173.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code173.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code173.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inl 2)]
private theorem increasing173 : MostafaCompact.increasing (vertices173.toList.map (vertexKey code173)) = true := Eq.refl true
private theorem verticesChecked173 : (letI := codeOrder code173; vertexVector code173.Vertex) = vertices173 :=
  vertexVector_of_increasing code173 vertices173 increasing173
private theorem edgesChecked173 : ((orderedEdges code173) == edges173) = true := Eq.refl true
private theorem adjRaw173 : ((predecessorsFrom code173 vertices173 edges173).toList == adj173.toList) = true := Eq.refl true
private theorem adjChecked173 : (letI := codeOrder code173; indexedPredecessors code173.graph) = adj173 := by
  rw [← predecessorsFrom_eq, verticesChecked173, beq_iff_eq.mp edgesChecked173]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw173)
private theorem checked173 :
    4 * codeD code173 < (Fintype.card code173.Vertex - 6) * codeC code173 :=
  MostafaFinal.strict_of_compact code173 adj173 witness173 scaled173 2
    adjChecked173.symm bfs173 scores173 margin173

private theorem key173 : MostafaFinal.ScoresOn 3 [[32, 275, 288, 550]] :=
  MostafaFinal.scoresOn_singleton_of_serial code173 [32, 275, 288, 550] (Eq.refl [32, 275, 288, 550]) (by decide) (by decide +kernel) checked173


private def code174 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 1, 5].get⟩
private def adj174 : Vector (List (Fin 12)) 12 := #v[[2], [3, 5, 6], [0, 6, 7, 11], [1, 4], [3, 5], [1, 4], [1, 2], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness174 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (5, 2), (3, 2), (6, 2), (7, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled174 : Vector Nat 12 := #v[0, 98, 148, 18, 2, 18, 112, 44, 20, 8, 20, 44]
private theorem bfs174 : bfsCheck 12 (adjData adj174) (witnessData witness174) = true := Eq.refl true
private theorem scores174 : scoresCheck 12 4 (witnessData witness174) scaled174.toList = true := Eq.refl true
private theorem margin174 : marginCheck 12 (adjData adj174) scaled174.toList = true := Eq.refl true
private def vertices174 : Vector code174.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code174.extra 3))⟩]
private def edges174 : List (code174.Vertex × code174.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code174.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code174.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inl 2)]
private theorem increasing174 : MostafaCompact.increasing (vertices174.toList.map (vertexKey code174)) = true := Eq.refl true
private theorem verticesChecked174 : (letI := codeOrder code174; vertexVector code174.Vertex) = vertices174 :=
  vertexVector_of_increasing code174 vertices174 increasing174
private theorem edgesChecked174 : ((orderedEdges code174) == edges174) = true := Eq.refl true
private theorem adjRaw174 : ((predecessorsFrom code174 vertices174 edges174).toList == adj174.toList) = true := Eq.refl true
private theorem adjChecked174 : (letI := codeOrder code174; indexedPredecessors code174.graph) = adj174 := by
  rw [← predecessorsFrom_eq, verticesChecked174, beq_iff_eq.mp edgesChecked174]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw174)
private theorem checked174 :
    4 * codeD code174 < (Fintype.card code174.Vertex - 6) * codeC code174 :=
  MostafaFinal.strict_of_compact code174 adj174 witness174 scaled174 4
    adjChecked174.symm bfs174 scores174 margin174

private theorem key174 : MostafaFinal.ScoresOn 3 [[32, 275, 289, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code174 [32, 275, 289, 549] (Eq.refl [32, 275, 289, 549]) (by decide) (by decide +kernel) checked174


private def code175 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 2, 4].get⟩
private def adj175 : Vector (List (Fin 12)) 12 := #v[[2], [3, 5, 6], [0, 7, 8, 11], [1, 4], [3, 5], [1, 4], [1, 7], [2, 6], [2, 9], [8, 10], [9, 11], [2, 10]]
private def witness175 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled175 : Vector Nat 12 := #v[0, 49, 70, 9, 1, 9, 56, 60, 16, 2, 2, 16]
private theorem bfs175 : bfsCheck 12 (adjData adj175) (witnessData witness175) = true := Eq.refl true
private theorem scores175 : scoresCheck 12 2 (witnessData witness175) scaled175.toList = true := Eq.refl true
private theorem margin175 : marginCheck 12 (adjData adj175) scaled175.toList = true := Eq.refl true
private def vertices175 : Vector code175.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code175.extra 3))⟩]
private def edges175 : List (code175.Vertex × code175.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code175.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code175.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code175.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code175.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code175.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code175.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inl 2)]
private theorem increasing175 : MostafaCompact.increasing (vertices175.toList.map (vertexKey code175)) = true := Eq.refl true
private theorem verticesChecked175 : (letI := codeOrder code175; vertexVector code175.Vertex) = vertices175 :=
  vertexVector_of_increasing code175 vertices175 increasing175
private theorem edgesChecked175 : ((orderedEdges code175) == edges175) = true := Eq.refl true
private theorem adjRaw175 : ((predecessorsFrom code175 vertices175 edges175).toList == adj175.toList) = true := Eq.refl true
private theorem adjChecked175 : (letI := codeOrder code175; indexedPredecessors code175.graph) = adj175 := by
  rw [← predecessorsFrom_eq, verticesChecked175, beq_iff_eq.mp edgesChecked175]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw175)
private theorem checked175 :
    4 * codeD code175 < (Fintype.card code175.Vertex - 6) * codeC code175 :=
  MostafaFinal.strict_of_compact code175 adj175 witness175 scaled175 2
    adjChecked175.symm bfs175 scores175 margin175

private theorem key175 : MostafaFinal.ScoresOn 3 [[32, 275, 290, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code175 [32, 275, 290, 548] (Eq.refl [32, 275, 290, 548]) (by decide) (by decide +kernel) checked175


private def code176 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 3, 3].get⟩
private def adj176 : Vector (List (Fin 12)) 12 := #v[[2], [3, 5, 6], [0, 8, 9, 11], [1, 4], [3, 5], [1, 4], [1, 7], [6, 8], [2, 7], [2, 10], [9, 11], [2, 10]]
private def witness176 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (2, 2), (6, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(6, 1), (1, 1), (5, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (6, 2), (2, 2), (7, 2), (8, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled176 : Vector Nat 12 := #v[0, 98, 126, 18, 2, 18, 112, 120, 120, 18, 2, 18]
private theorem bfs176 : bfsCheck 12 (adjData adj176) (witnessData witness176) = true := Eq.refl true
private theorem scores176 : scoresCheck 12 4 (witnessData witness176) scaled176.toList = true := Eq.refl true
private theorem margin176 : marginCheck 12 (adjData adj176) scaled176.toList = true := Eq.refl true
private def vertices176 : Vector code176.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code176.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code176.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code176.extra 3))⟩]
private def edges176 : List (code176.Vertex × code176.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code176.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code176.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code176.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code176.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code176.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code176.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code176.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code176.extra 3))⟩, Sum.inl 2)]
private theorem increasing176 : MostafaCompact.increasing (vertices176.toList.map (vertexKey code176)) = true := Eq.refl true
private theorem verticesChecked176 : (letI := codeOrder code176; vertexVector code176.Vertex) = vertices176 :=
  vertexVector_of_increasing code176 vertices176 increasing176
private theorem edgesChecked176 : ((orderedEdges code176) == edges176) = true := Eq.refl true
private theorem adjRaw176 : ((predecessorsFrom code176 vertices176 edges176).toList == adj176.toList) = true := Eq.refl true
private theorem adjChecked176 : (letI := codeOrder code176; indexedPredecessors code176.graph) = adj176 := by
  rw [← predecessorsFrom_eq, verticesChecked176, beq_iff_eq.mp edgesChecked176]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw176)
private theorem checked176 :
    4 * codeD code176 < (Fintype.card code176.Vertex - 6) * codeC code176 :=
  MostafaFinal.strict_of_compact code176 adj176 witness176 scaled176 4
    adjChecked176.symm bfs176 scores176 margin176

private theorem key176 : MostafaFinal.ScoresOn 3 [[32, 275, 291, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code176 [32, 275, 291, 547] (Eq.refl [32, 275, 291, 547]) (by decide) (by decide +kernel) checked176


private def code177 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 0, 5].get⟩
private def adj177 : Vector (List (Fin 12)) 12 := #v[[2], [2, 3, 6], [0, 1, 7, 11], [1, 4], [3, 5], [4, 6], [1, 5], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness177 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (4, 2), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled177 : Vector Nat 12 := #v[0, 58, 74, 16, 2, 2, 16, 22, 10, 4, 10, 22]
private theorem bfs177 : bfsCheck 12 (adjData adj177) (witnessData witness177) = true := Eq.refl true
private theorem scores177 : scoresCheck 12 2 (witnessData witness177) scaled177.toList = true := Eq.refl true
private theorem margin177 : marginCheck 12 (adjData adj177) scaled177.toList = true := Eq.refl true
private def vertices177 : Vector code177.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code177.extra 3))⟩]
private def edges177 : List (code177.Vertex × code177.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code177.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code177.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code177.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code177.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code177.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code177.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code177.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code177.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code177.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inl 2)]
private theorem increasing177 : MostafaCompact.increasing (vertices177.toList.map (vertexKey code177)) = true := Eq.refl true
private theorem verticesChecked177 : (letI := codeOrder code177; vertexVector code177.Vertex) = vertices177 :=
  vertexVector_of_increasing code177 vertices177 increasing177
private theorem edgesChecked177 : ((orderedEdges code177) == edges177) = true := Eq.refl true
private theorem adjRaw177 : ((predecessorsFrom code177 vertices177 edges177).toList == adj177.toList) = true := Eq.refl true
private theorem adjChecked177 : (letI := codeOrder code177; indexedPredecessors code177.graph) = adj177 := by
  rw [← predecessorsFrom_eq, verticesChecked177, beq_iff_eq.mp edgesChecked177]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw177)
private theorem checked177 :
    4 * codeD code177 < (Fintype.card code177.Vertex - 6) * codeC code177 :=
  MostafaFinal.strict_of_compact code177 adj177 witness177 scaled177 2
    adjChecked177.symm bfs177 scores177 margin177

private theorem key177 : MostafaFinal.ScoresOn 3 [[32, 276, 288, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code177 [32, 276, 288, 549] (Eq.refl [32, 276, 288, 549]) (by decide) (by decide +kernel) checked177


private def code178 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 1, 4].get⟩
private def adj178 : Vector (List (Fin 12)) 12 := #v[[2], [3, 6, 7], [0, 6, 8, 11], [1, 4], [3, 5], [4, 7], [1, 2], [1, 5], [2, 9], [8, 10], [9, 11], [2, 10]]
private def witness178 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled178 : Vector Nat 12 := #v[0, 29, 35, 8, 1, 1, 30, 8, 8, 1, 1, 8]
private theorem bfs178 : bfsCheck 12 (adjData adj178) (witnessData witness178) = true := Eq.refl true
private theorem scores178 : scoresCheck 12 1 (witnessData witness178) scaled178.toList = true := Eq.refl true
private theorem margin178 : marginCheck 12 (adjData adj178) scaled178.toList = true := Eq.refl true
private def vertices178 : Vector code178.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code178.extra 3))⟩]
private def edges178 : List (code178.Vertex × code178.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code178.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code178.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code178.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code178.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code178.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code178.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code178.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inl 2)]
private theorem increasing178 : MostafaCompact.increasing (vertices178.toList.map (vertexKey code178)) = true := Eq.refl true
private theorem verticesChecked178 : (letI := codeOrder code178; vertexVector code178.Vertex) = vertices178 :=
  vertexVector_of_increasing code178 vertices178 increasing178
private theorem edgesChecked178 : ((orderedEdges code178) == edges178) = true := Eq.refl true
private theorem adjRaw178 : ((predecessorsFrom code178 vertices178 edges178).toList == adj178.toList) = true := Eq.refl true
private theorem adjChecked178 : (letI := codeOrder code178; indexedPredecessors code178.graph) = adj178 := by
  rw [← predecessorsFrom_eq, verticesChecked178, beq_iff_eq.mp edgesChecked178]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw178)
private theorem checked178 :
    4 * codeD code178 < (Fintype.card code178.Vertex - 6) * codeC code178 :=
  MostafaFinal.strict_of_compact code178 adj178 witness178 scaled178 1
    adjChecked178.symm bfs178 scores178 margin178

private theorem key178 : MostafaFinal.ScoresOn 3 [[32, 276, 289, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code178 [32, 276, 289, 548] (Eq.refl [32, 276, 289, 548]) (by decide) (by decide +kernel) checked178


private def code179 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 2, 3].get⟩
private def adj179 : Vector (List (Fin 12)) 12 := #v[[2], [3, 6, 8], [0, 7, 9, 11], [1, 4], [3, 5], [4, 8], [1, 7], [2, 6], [1, 5], [2, 10], [9, 11], [2, 10]]
private def witness179 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (5, 2), (2, 2), (6, 2), (7, 2), (7, 2), (4, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled179 : Vector Nat 12 := #v[0, 58, 63, 16, 2, 2, 60, 60, 16, 9, 1, 9]
private theorem bfs179 : bfsCheck 12 (adjData adj179) (witnessData witness179) = true := Eq.refl true
private theorem scores179 : scoresCheck 12 2 (witnessData witness179) scaled179.toList = true := Eq.refl true
private theorem margin179 : marginCheck 12 (adjData adj179) scaled179.toList = true := Eq.refl true
private def vertices179 : Vector code179.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code179.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code179.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code179.extra 3))⟩]
private def edges179 : List (code179.Vertex × code179.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code179.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code179.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code179.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code179.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code179.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code179.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code179.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code179.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code179.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code179.extra 3))⟩, Sum.inl 2)]
private theorem increasing179 : MostafaCompact.increasing (vertices179.toList.map (vertexKey code179)) = true := Eq.refl true
private theorem verticesChecked179 : (letI := codeOrder code179; vertexVector code179.Vertex) = vertices179 :=
  vertexVector_of_increasing code179 vertices179 increasing179
private theorem edgesChecked179 : ((orderedEdges code179) == edges179) = true := Eq.refl true
private theorem adjRaw179 : ((predecessorsFrom code179 vertices179 edges179).toList == adj179.toList) = true := Eq.refl true
private theorem adjChecked179 : (letI := codeOrder code179; indexedPredecessors code179.graph) = adj179 := by
  rw [← predecessorsFrom_eq, verticesChecked179, beq_iff_eq.mp edgesChecked179]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw179)
private theorem checked179 :
    4 * codeD code179 < (Fintype.card code179.Vertex - 6) * codeC code179 :=
  MostafaFinal.strict_of_compact code179 adj179 witness179 scaled179 2
    adjChecked179.symm bfs179 scores179 margin179

private theorem key179 : MostafaFinal.ScoresOn 3 [[32, 276, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code179 [32, 276, 290, 547] (Eq.refl [32, 276, 290, 547]) (by decide) (by decide +kernel) checked179


private def code180 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 5, 0, 4].get⟩
private def adj180 : Vector (List (Fin 12)) 12 := #v[[2], [2, 3, 11], [0, 1, 7, 10], [1, 4], [3, 5], [4, 6], [5, 11], [2, 8], [7, 9], [8, 10], [2, 9], [1, 6]]
private def witness180 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 2)], #v[(5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1)]]
private def scaled180 : Vector Nat 12 := #v[0, 64, 70, 22, 10, 4, 10, 16, 2, 2, 16, 22]
private theorem bfs180 : bfsCheck 12 (adjData adj180) (witnessData witness180) = true := Eq.refl true
private theorem scores180 : scoresCheck 12 2 (witnessData witness180) scaled180.toList = true := Eq.refl true
private theorem margin180 : marginCheck 12 (adjData adj180) scaled180.toList = true := Eq.refl true
private def vertices180 : Vector code180.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code180.extra 1))⟩]
private def edges180 : List (code180.Vertex × code180.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code180.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code180.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code180.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code180.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inl 2)]
private theorem increasing180 : MostafaCompact.increasing (vertices180.toList.map (vertexKey code180)) = true := Eq.refl true
private theorem verticesChecked180 : (letI := codeOrder code180; vertexVector code180.Vertex) = vertices180 :=
  vertexVector_of_increasing code180 vertices180 increasing180
private theorem edgesChecked180 : ((orderedEdges code180) == edges180) = true := Eq.refl true
private theorem adjRaw180 : ((predecessorsFrom code180 vertices180 edges180).toList == adj180.toList) = true := Eq.refl true
private theorem adjChecked180 : (letI := codeOrder code180; indexedPredecessors code180.graph) = adj180 := by
  rw [← predecessorsFrom_eq, verticesChecked180, beq_iff_eq.mp edgesChecked180]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw180)
private theorem checked180 :
    4 * codeD code180 < (Fintype.card code180.Vertex - 6) * codeC code180 :=
  MostafaFinal.strict_of_compact code180 adj180 witness180 scaled180 2
    adjChecked180.symm bfs180 scores180 margin180

private theorem key180 : MostafaFinal.ScoresOn 3 [[32, 277, 288, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code180 [32, 277, 288, 548] (Eq.refl [32, 277, 288, 548]) (by decide) (by decide +kernel) checked180


private def code181 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 5, 1, 3].get⟩
private def adj181 : Vector (List (Fin 12)) 12 := #v[[2], [3, 6, 11], [0, 6, 8, 10], [1, 4], [3, 5], [4, 7], [1, 2], [5, 11], [2, 9], [8, 10], [2, 9], [1, 7]]
private def witness181 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (2, 1), (3, 2), (2, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 2)], #v[(6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (4, 2), (1, 1), (6, 2), (7, 4), (6, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1)], #v[(3, 2), (4, 2), (2, 2), (5, 2), (6, 2), (7, 4), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1)]]
private def scaled181 : Vector Nat 12 := #v[0, 128, 126, 44, 20, 8, 120, 20, 18, 2, 18, 44]
private theorem bfs181 : bfsCheck 12 (adjData adj181) (witnessData witness181) = true := Eq.refl true
private theorem scores181 : scoresCheck 12 4 (witnessData witness181) scaled181.toList = true := Eq.refl true
private theorem margin181 : marginCheck 12 (adjData adj181) scaled181.toList = true := Eq.refl true
private def vertices181 : Vector code181.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code181.extra 1))⟩]
private def edges181 : List (code181.Vertex × code181.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code181.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code181.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inl 2)]
private theorem increasing181 : MostafaCompact.increasing (vertices181.toList.map (vertexKey code181)) = true := Eq.refl true
private theorem verticesChecked181 : (letI := codeOrder code181; vertexVector code181.Vertex) = vertices181 :=
  vertexVector_of_increasing code181 vertices181 increasing181
private theorem edgesChecked181 : ((orderedEdges code181) == edges181) = true := Eq.refl true
private theorem adjRaw181 : ((predecessorsFrom code181 vertices181 edges181).toList == adj181.toList) = true := Eq.refl true
private theorem adjChecked181 : (letI := codeOrder code181; indexedPredecessors code181.graph) = adj181 := by
  rw [← predecessorsFrom_eq, verticesChecked181, beq_iff_eq.mp edgesChecked181]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw181)
private theorem checked181 :
    4 * codeD code181 < (Fintype.card code181.Vertex - 6) * codeC code181 :=
  MostafaFinal.strict_of_compact code181 adj181 witness181 scaled181 4
    adjChecked181.symm bfs181 scores181 margin181

private theorem key181 : MostafaFinal.ScoresOn 3 [[32, 277, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code181 [32, 277, 289, 547] (Eq.refl [32, 277, 289, 547]) (by decide) (by decide +kernel) checked181


private def code182 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 6, 0, 3].get⟩
private def adj182 : Vector (List (Fin 12)) 12 := #v[[2], [2, 3, 11], [0, 1, 7, 9], [1, 4], [3, 5], [4, 6], [5, 10], [2, 8], [7, 9], [2, 8], [6, 11], [1, 10]]
private def witness182 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 2), (2, 1), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1)], #v[(5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1)], #v[(5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 1)], #v[(3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (6, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]
private def scaled182 : Vector Nat 12 := #v[0, 66, 63, 26, 16, 6, 6, 9, 1, 9, 16, 26]
private theorem bfs182 : bfsCheck 12 (adjData adj182) (witnessData witness182) = true := Eq.refl true
private theorem scores182 : scoresCheck 12 2 (witnessData witness182) scaled182.toList = true := Eq.refl true
private theorem margin182 : marginCheck 12 (adjData adj182) scaled182.toList = true := Eq.refl true
private def vertices182 : Vector code182.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code182.extra 1))⟩]
private def edges182 : List (code182.Vertex × code182.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code182.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code182.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code182.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inl 2)]
private theorem increasing182 : MostafaCompact.increasing (vertices182.toList.map (vertexKey code182)) = true := Eq.refl true
private theorem verticesChecked182 : (letI := codeOrder code182; vertexVector code182.Vertex) = vertices182 :=
  vertexVector_of_increasing code182 vertices182 increasing182
private theorem edgesChecked182 : ((orderedEdges code182) == edges182) = true := Eq.refl true
private theorem adjRaw182 : ((predecessorsFrom code182 vertices182 edges182).toList == adj182.toList) = true := Eq.refl true
private theorem adjChecked182 : (letI := codeOrder code182; indexedPredecessors code182.graph) = adj182 := by
  rw [← predecessorsFrom_eq, verticesChecked182, beq_iff_eq.mp edgesChecked182]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw182)
private theorem checked182 :
    4 * codeD code182 < (Fintype.card code182.Vertex - 6) * codeC code182 :=
  MostafaFinal.strict_of_compact code182 adj182 witness182 scaled182 2
    adjChecked182.symm bfs182 scores182 margin182

private theorem key182 : MostafaFinal.ScoresOn 3 [[32, 278, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code182 [32, 278, 288, 547] (Eq.refl [32, 278, 288, 547]) (by decide) (by decide +kernel) checked182


private def code183 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 0, 5].get⟩
private def adj183 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 7, 11], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness183 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (4, 2), (3, 2), (5, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled183 : Vector Nat 12 := #v[0, 40, 98, 160, 18, 2, 18, 44, 20, 8, 20, 44]
private theorem bfs183 : bfsCheck 12 (adjData adj183) (witnessData witness183) = true := Eq.refl true
private theorem scores183 : scoresCheck 12 4 (witnessData witness183) scaled183.toList = true := Eq.refl true
private theorem margin183 : marginCheck 12 (adjData adj183) scaled183.toList = true := Eq.refl true
private def vertices183 : Vector code183.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code183.extra 3))⟩]
private def edges183 : List (code183.Vertex × code183.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code183.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code183.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code183.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code183.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code183.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code183.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code183.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code183.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inl 2)]
private theorem increasing183 : MostafaCompact.increasing (vertices183.toList.map (vertexKey code183)) = true := Eq.refl true
private theorem verticesChecked183 : (letI := codeOrder code183; vertexVector code183.Vertex) = vertices183 :=
  vertexVector_of_increasing code183 vertices183 increasing183
private theorem edgesChecked183 : ((orderedEdges code183) == edges183) = true := Eq.refl true
private theorem adjRaw183 : ((predecessorsFrom code183 vertices183 edges183).toList == adj183.toList) = true := Eq.refl true
private theorem adjChecked183 : (letI := codeOrder code183; indexedPredecessors code183.graph) = adj183 := by
  rw [← predecessorsFrom_eq, verticesChecked183, beq_iff_eq.mp edgesChecked183]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw183)
private theorem checked183 :
    4 * codeD code183 < (Fintype.card code183.Vertex - 6) * codeC code183 :=
  MostafaFinal.strict_of_compact code183 adj183 witness183 scaled183 4
    adjChecked183.symm bfs183 scores183 margin183

private theorem key183 : MostafaFinal.ScoresOn 3 [[33, 275, 288, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code183 [33, 275, 288, 549] (Eq.refl [33, 275, 288, 549]) (by decide) (by decide +kernel) checked183


private def code184 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 1, 4].get⟩
private def adj184 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 7, 8, 11], [2, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [3, 10]]
private def witness184 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled184 : Vector Nat 12 := #v[0, 20, 49, 78, 9, 1, 9, 56, 16, 2, 2, 16]
private theorem bfs184 : bfsCheck 12 (adjData adj184) (witnessData witness184) = true := Eq.refl true
private theorem scores184 : scoresCheck 12 2 (witnessData witness184) scaled184.toList = true := Eq.refl true
private theorem margin184 : marginCheck 12 (adjData adj184) scaled184.toList = true := Eq.refl true
private def vertices184 : Vector code184.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code184.extra 3))⟩]
private def edges184 : List (code184.Vertex × code184.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code184.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code184.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code184.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code184.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code184.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code184.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inl 2)]
private theorem increasing184 : MostafaCompact.increasing (vertices184.toList.map (vertexKey code184)) = true := Eq.refl true
private theorem verticesChecked184 : (letI := codeOrder code184; vertexVector code184.Vertex) = vertices184 :=
  vertexVector_of_increasing code184 vertices184 increasing184
private theorem edgesChecked184 : ((orderedEdges code184) == edges184) = true := Eq.refl true
private theorem adjRaw184 : ((predecessorsFrom code184 vertices184 edges184).toList == adj184.toList) = true := Eq.refl true
private theorem adjChecked184 : (letI := codeOrder code184; indexedPredecessors code184.graph) = adj184 := by
  rw [← predecessorsFrom_eq, verticesChecked184, beq_iff_eq.mp edgesChecked184]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw184)
private theorem checked184 :
    4 * codeD code184 < (Fintype.card code184.Vertex - 6) * codeC code184 :=
  MostafaFinal.strict_of_compact code184 adj184 witness184 scaled184 2
    adjChecked184.symm bfs184 scores184 margin184

private theorem key184 : MostafaFinal.ScoresOn 3 [[33, 275, 289, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code184 [33, 275, 289, 548] (Eq.refl [33, 275, 289, 548]) (by decide) (by decide +kernel) checked184


private def code185 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 2, 3].get⟩
private def adj185 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 8, 9, 11], [2, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [3, 10]]
private def witness185 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (5, 2), (2, 2), (6, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled185 : Vector Nat 12 := #v[0, 40, 98, 146, 18, 2, 18, 112, 120, 18, 2, 18]
private theorem bfs185 : bfsCheck 12 (adjData adj185) (witnessData witness185) = true := Eq.refl true
private theorem scores185 : scoresCheck 12 4 (witnessData witness185) scaled185.toList = true := Eq.refl true
private theorem margin185 : marginCheck 12 (adjData adj185) scaled185.toList = true := Eq.refl true
private def vertices185 : Vector code185.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code185.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code185.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code185.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code185.extra 3))⟩]
private def edges185 : List (code185.Vertex × code185.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code185.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code185.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code185.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code185.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code185.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code185.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code185.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code185.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code185.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code185.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code185.extra 3))⟩, Sum.inl 2)]
private theorem increasing185 : MostafaCompact.increasing (vertices185.toList.map (vertexKey code185)) = true := Eq.refl true
private theorem verticesChecked185 : (letI := codeOrder code185; vertexVector code185.Vertex) = vertices185 :=
  vertexVector_of_increasing code185 vertices185 increasing185
private theorem edgesChecked185 : ((orderedEdges code185) == edges185) = true := Eq.refl true
private theorem adjRaw185 : ((predecessorsFrom code185 vertices185 edges185).toList == adj185.toList) = true := Eq.refl true
private theorem adjChecked185 : (letI := codeOrder code185; indexedPredecessors code185.graph) = adj185 := by
  rw [← predecessorsFrom_eq, verticesChecked185, beq_iff_eq.mp edgesChecked185]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw185)
private theorem checked185 :
    4 * codeD code185 < (Fintype.card code185.Vertex - 6) * codeC code185 :=
  MostafaFinal.strict_of_compact code185 adj185 witness185 scaled185 4
    adjChecked185.symm bfs185 scores185 margin185

private theorem key185 : MostafaFinal.ScoresOn 3 [[33, 275, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code185 [33, 275, 290, 547] (Eq.refl [33, 275, 290, 547]) (by decide) (by decide +kernel) checked185

def keys : List (List ℕ) := [[33, 275, 289, 547],
  [33, 276, 288, 547],
  [34, 275, 288, 547],
  [32, 275, 288, 550],
  [32, 275, 289, 549],
  [32, 275, 290, 548],
  [32, 275, 291, 547],
  [32, 276, 288, 549],
  [32, 276, 289, 548],
  [32, 276, 290, 547],
  [32, 277, 288, 548],
  [32, 277, 289, 547],
  [32, 278, 288, 547],
  [33, 275, 288, 549],
  [33, 275, 289, 548],
  [33, 275, 290, 547]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key170, MostafaFinal.scoresOn_append.mpr
        ⟨key171, MostafaFinal.scoresOn_append.mpr
          ⟨key172, MostafaFinal.scoresOn_append.mpr
            ⟨key173, MostafaFinal.scoresOn_append.mpr
              ⟨key174, MostafaFinal.scoresOn_append.mpr
                ⟨key175, MostafaFinal.scoresOn_append.mpr
                  ⟨key176, MostafaFinal.scoresOn_append.mpr
                    ⟨key177, MostafaFinal.scoresOn_append.mpr
                      ⟨key178, MostafaFinal.scoresOn_append.mpr
                        ⟨key179, MostafaFinal.scoresOn_append.mpr
                          ⟨key180, MostafaFinal.scoresOn_append.mpr
                            ⟨key181, MostafaFinal.scoresOn_append.mpr
                              ⟨key182, MostafaFinal.scoresOn_append.mpr
                                ⟨key183, MostafaFinal.scoresOn_append.mpr
                                  ⟨key184, key185⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At170N16
