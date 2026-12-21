/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At330N16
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
namespace Orbit3At330N16

private def code330 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 3, 6].get⟩
private def adj330 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 6, 12], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness330 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (3, 1), (4, 2), (4, 1), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled330 : Vector Nat 13 := #v[0, 22, 48, 74, 8, 2, 12, 27, 17, 10, 12, 21, 31]
private theorem bfs330 : bfsCheck 13 (adjData adj330) (witnessData witness330) = true := Eq.refl true
private theorem scores330 : scoresCheck 13 2 (witnessData witness330) scaled330.toList = true := Eq.refl true
private theorem margin330 : marginCheck 13 (adjData adj330) scaled330.toList = true := Eq.refl true
private def vertices330 : Vector code330.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code330.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code330.extra 3))⟩]
private def edges330 : List (code330.Vertex × code330.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code330.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code330.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code330.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code330.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code330.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code330.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code330.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code330.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code330.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code330.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code330.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code330.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code330.extra 3))⟩, Sum.inl 2)]
private theorem increasing330 : MostafaCompact.increasing (vertices330.toList.map (vertexKey code330)) = true := Eq.refl true
private theorem verticesChecked330 : (letI := codeOrder code330; vertexVector code330.Vertex) = vertices330 :=
  vertexVector_of_increasing code330 vertices330 increasing330
private theorem edgesChecked330 : ((orderedEdges code330) == edges330) = true := Eq.refl true
private theorem adjRaw330 : ((predecessorsFrom code330 vertices330 edges330).toList == adj330.toList) = true := Eq.refl true
private theorem adjChecked330 : (letI := codeOrder code330; indexedPredecessors code330.graph) = adj330 := by
  rw [← predecessorsFrom_eq, verticesChecked330, beq_iff_eq.mp edgesChecked330]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw330)
private theorem checked330 :
    4 * codeD code330 < (Fintype.card code330.Vertex - 6) * codeC code330 :=
  MostafaFinal.strict_of_compact code330 adj330 witness330 scaled330 2
    adjChecked330.symm bfs330 scores330 margin330

private theorem key330 : MostafaFinal.ScoresOn 3 [[33, 288, 291, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code330 [33, 288, 291, 294] (Eq.refl [33, 288, 291, 294]) (by decide) (by decide +kernel) checked330


private def code331 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 4, 5].get⟩
private def adj331 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 8], [1, 2, 7, 12], [2, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness331 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled331 : Vector Nat 13 := #v[0, 22, 50, 76, 16, 6, 8, 20, 22, 10, 6, 14, 26]
private theorem bfs331 : bfsCheck 13 (adjData adj331) (witnessData witness331) = true := Eq.refl true
private theorem scores331 : scoresCheck 13 2 (witnessData witness331) scaled331.toList = true := Eq.refl true
private theorem margin331 : marginCheck 13 (adjData adj331) scaled331.toList = true := Eq.refl true
private def vertices331 : Vector code331.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code331.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code331.extra 3))⟩]
private def edges331 : List (code331.Vertex × code331.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code331.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code331.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code331.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code331.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code331.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code331.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code331.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code331.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code331.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code331.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code331.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code331.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code331.extra 3))⟩, Sum.inl 2)]
private theorem increasing331 : MostafaCompact.increasing (vertices331.toList.map (vertexKey code331)) = true := Eq.refl true
private theorem verticesChecked331 : (letI := codeOrder code331; vertexVector code331.Vertex) = vertices331 :=
  vertexVector_of_increasing code331 vertices331 increasing331
private theorem edgesChecked331 : ((orderedEdges code331) == edges331) = true := Eq.refl true
private theorem adjRaw331 : ((predecessorsFrom code331 vertices331 edges331).toList == adj331.toList) = true := Eq.refl true
private theorem adjChecked331 : (letI := codeOrder code331; indexedPredecessors code331.graph) = adj331 := by
  rw [← predecessorsFrom_eq, verticesChecked331, beq_iff_eq.mp edgesChecked331]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw331)
private theorem checked331 :
    4 * codeD code331 < (Fintype.card code331.Vertex - 6) * codeC code331 :=
  MostafaFinal.strict_of_compact code331 adj331 witness331 scaled331 2
    adjChecked331.symm bfs331 scores331 margin331

private theorem key331 : MostafaFinal.ScoresOn 3 [[33, 288, 292, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code331 [33, 288, 292, 293] (Eq.refl [33, 288, 292, 293]) (by decide) (by decide +kernel) checked331


private def code332 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 1, 7].get⟩
private def adj332 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 6], [1, 4, 5, 12], [2, 3], [2, 3], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness332 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 2), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(7, 3), (6, 3), (3, 1), (5, 3), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled332 : Vector Nat 13 := #v[0, 66, 107, 195, 48, 48, 84, 64, 48, 48, 64, 84, 104]
private theorem bfs332 : bfsCheck 13 (adjData adj332) (witnessData witness332) = true := Eq.refl true
private theorem scores332 : scoresCheck 13 6 (witnessData witness332) scaled332.toList = true := Eq.refl true
private theorem margin332 : marginCheck 13 (adjData adj332) scaled332.toList = true := Eq.refl true
private def vertices332 : Vector code332.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code332.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code332.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code332.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code332.extra 3))⟩]
private def edges332 : List (code332.Vertex × code332.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code332.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code332.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code332.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code332.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code332.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code332.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code332.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code332.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code332.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code332.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code332.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code332.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code332.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code332.extra 3))⟩, Sum.inl 2)]
private theorem increasing332 : MostafaCompact.increasing (vertices332.toList.map (vertexKey code332)) = true := Eq.refl true
private theorem verticesChecked332 : (letI := codeOrder code332; vertexVector code332.Vertex) = vertices332 :=
  vertexVector_of_increasing code332 vertices332 increasing332
private theorem edgesChecked332 : ((orderedEdges code332) == edges332) = true := Eq.refl true
private theorem adjRaw332 : ((predecessorsFrom code332 vertices332 edges332).toList == adj332.toList) = true := Eq.refl true
private theorem adjChecked332 : (letI := codeOrder code332; indexedPredecessors code332.graph) = adj332 := by
  rw [← predecessorsFrom_eq, verticesChecked332, beq_iff_eq.mp edgesChecked332]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw332)
private theorem checked332 :
    4 * codeD code332 < (Fintype.card code332.Vertex - 6) * codeC code332 :=
  MostafaFinal.strict_of_compact code332 adj332 witness332 scaled332 6
    adjChecked332.symm bfs332 scores332 margin332

private theorem key332 : MostafaFinal.ScoresOn 3 [[33, 289, 289, 295]] :=
  MostafaFinal.scoresOn_singleton_of_serial code332 [33, 289, 289, 295] (Eq.refl [33, 289, 289, 295]) (by decide) (by decide +kernel) checked332


private def code333 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 2, 6].get⟩
private def adj333 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 7], [1, 4, 6, 12], [2, 3], [2, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness333 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled333 : Vector Nat 13 := #v[0, 22, 34, 66, 24, 7, 11, 24, 16, 13, 17, 24, 32]
private theorem bfs333 : bfsCheck 13 (adjData adj333) (witnessData witness333) = true := Eq.refl true
private theorem scores333 : scoresCheck 13 2 (witnessData witness333) scaled333.toList = true := Eq.refl true
private theorem margin333 : marginCheck 13 (adjData adj333) scaled333.toList = true := Eq.refl true
private def vertices333 : Vector code333.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code333.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code333.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code333.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code333.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code333.extra 3))⟩]
private def edges333 : List (code333.Vertex × code333.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code333.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code333.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code333.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code333.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code333.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code333.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code333.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code333.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code333.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code333.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code333.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code333.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code333.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code333.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code333.extra 3))⟩, Sum.inl 2)]
private theorem increasing333 : MostafaCompact.increasing (vertices333.toList.map (vertexKey code333)) = true := Eq.refl true
private theorem verticesChecked333 : (letI := codeOrder code333; vertexVector code333.Vertex) = vertices333 :=
  vertexVector_of_increasing code333 vertices333 increasing333
private theorem edgesChecked333 : ((orderedEdges code333) == edges333) = true := Eq.refl true
private theorem adjRaw333 : ((predecessorsFrom code333 vertices333 edges333).toList == adj333.toList) = true := Eq.refl true
private theorem adjChecked333 : (letI := codeOrder code333; indexedPredecessors code333.graph) = adj333 := by
  rw [← predecessorsFrom_eq, verticesChecked333, beq_iff_eq.mp edgesChecked333]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw333)
private theorem checked333 :
    4 * codeD code333 < (Fintype.card code333.Vertex - 6) * codeC code333 :=
  MostafaFinal.strict_of_compact code333 adj333 witness333 scaled333 2
    adjChecked333.symm bfs333 scores333 margin333

private theorem key333 : MostafaFinal.ScoresOn 3 [[33, 289, 290, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code333 [33, 289, 290, 294] (Eq.refl [33, 289, 290, 294]) (by decide) (by decide +kernel) checked333


private def code334 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 3, 5].get⟩
private def adj334 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 8], [1, 4, 7, 12], [2, 3], [2, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness334 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (5, 3), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled334 : Vector Nat 13 := #v[0, 66, 113, 209, 79, 32, 28, 50, 60, 38, 37, 56, 84]
private theorem bfs334 : bfsCheck 13 (adjData adj334) (witnessData witness334) = true := Eq.refl true
private theorem scores334 : scoresCheck 13 6 (witnessData witness334) scaled334.toList = true := Eq.refl true
private theorem margin334 : marginCheck 13 (adjData adj334) scaled334.toList = true := Eq.refl true
private def vertices334 : Vector code334.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code334.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code334.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code334.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code334.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code334.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code334.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code334.extra 3))⟩]
private def edges334 : List (code334.Vertex × code334.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code334.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code334.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code334.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code334.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code334.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code334.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code334.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code334.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code334.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code334.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code334.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code334.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code334.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code334.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code334.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code334.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code334.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code334.extra 3))⟩, Sum.inl 2)]
private theorem increasing334 : MostafaCompact.increasing (vertices334.toList.map (vertexKey code334)) = true := Eq.refl true
private theorem verticesChecked334 : (letI := codeOrder code334; vertexVector code334.Vertex) = vertices334 :=
  vertexVector_of_increasing code334 vertices334 increasing334
private theorem edgesChecked334 : ((orderedEdges code334) == edges334) = true := Eq.refl true
private theorem adjRaw334 : ((predecessorsFrom code334 vertices334 edges334).toList == adj334.toList) = true := Eq.refl true
private theorem adjChecked334 : (letI := codeOrder code334; indexedPredecessors code334.graph) = adj334 := by
  rw [← predecessorsFrom_eq, verticesChecked334, beq_iff_eq.mp edgesChecked334]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw334)
private theorem checked334 :
    4 * codeD code334 < (Fintype.card code334.Vertex - 6) * codeC code334 :=
  MostafaFinal.strict_of_compact code334 adj334 witness334 scaled334 6
    adjChecked334.symm bfs334 scores334 margin334

private theorem key334 : MostafaFinal.ScoresOn 3 [[33, 289, 291, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code334 [33, 289, 291, 293] (Eq.refl [33, 289, 291, 293]) (by decide) (by decide +kernel) checked334


private def code335 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 4, 4].get⟩
private def adj335 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 9], [1, 4, 8, 12], [2, 3], [2, 6], [5, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [3, 11]]
private def witness335 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled335 : Vector Nat 13 := #v[0, 22, 38, 70, 26, 14, 9, 13, 22, 14, 9, 13, 22]
private theorem bfs335 : bfsCheck 13 (adjData adj335) (witnessData witness335) = true := Eq.refl true
private theorem scores335 : scoresCheck 13 2 (witnessData witness335) scaled335.toList = true := Eq.refl true
private theorem margin335 : marginCheck 13 (adjData adj335) scaled335.toList = true := Eq.refl true
private def vertices335 : Vector code335.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code335.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code335.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code335.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code335.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code335.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code335.extra 3))⟩]
private def edges335 : List (code335.Vertex × code335.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code335.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code335.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code335.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code335.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code335.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code335.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code335.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code335.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code335.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code335.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code335.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code335.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code335.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code335.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code335.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code335.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code335.extra 3))⟩, Sum.inl 2)]
private theorem increasing335 : MostafaCompact.increasing (vertices335.toList.map (vertexKey code335)) = true := Eq.refl true
private theorem verticesChecked335 : (letI := codeOrder code335; vertexVector code335.Vertex) = vertices335 :=
  vertexVector_of_increasing code335 vertices335 increasing335
private theorem edgesChecked335 : ((orderedEdges code335) == edges335) = true := Eq.refl true
private theorem adjRaw335 : ((predecessorsFrom code335 vertices335 edges335).toList == adj335.toList) = true := Eq.refl true
private theorem adjChecked335 : (letI := codeOrder code335; indexedPredecessors code335.graph) = adj335 := by
  rw [← predecessorsFrom_eq, verticesChecked335, beq_iff_eq.mp edgesChecked335]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw335)
private theorem checked335 :
    4 * codeD code335 < (Fintype.card code335.Vertex - 6) * codeC code335 :=
  MostafaFinal.strict_of_compact code335 adj335 witness335 scaled335 2
    adjChecked335.symm bfs335 scores335 margin335

private theorem key335 : MostafaFinal.ScoresOn 3 [[33, 289, 292, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code335 [33, 289, 292, 292] (Eq.refl [33, 289, 292, 292]) (by decide) (by decide +kernel) checked335


private def code336 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 2, 2, 5].get⟩
private def adj336 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 8], [1, 5, 7, 12], [2, 5], [3, 4], [2, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness336 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled336 : Vector Nat 13 := #v[0, 22, 30, 66, 14, 18, 14, 18, 18, 14, 16, 22, 30]
private theorem bfs336 : bfsCheck 13 (adjData adj336) (witnessData witness336) = true := Eq.refl true
private theorem scores336 : scoresCheck 13 2 (witnessData witness336) scaled336.toList = true := Eq.refl true
private theorem margin336 : marginCheck 13 (adjData adj336) scaled336.toList = true := Eq.refl true
private def vertices336 : Vector code336.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code336.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code336.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code336.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code336.extra 3))⟩]
private def edges336 : List (code336.Vertex × code336.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code336.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code336.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code336.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code336.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code336.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code336.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code336.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code336.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code336.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code336.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code336.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code336.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code336.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code336.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code336.extra 3))⟩, Sum.inl 2)]
private theorem increasing336 : MostafaCompact.increasing (vertices336.toList.map (vertexKey code336)) = true := Eq.refl true
private theorem verticesChecked336 : (letI := codeOrder code336; vertexVector code336.Vertex) = vertices336 :=
  vertexVector_of_increasing code336 vertices336 increasing336
private theorem edgesChecked336 : ((orderedEdges code336) == edges336) = true := Eq.refl true
private theorem adjRaw336 : ((predecessorsFrom code336 vertices336 edges336).toList == adj336.toList) = true := Eq.refl true
private theorem adjChecked336 : (letI := codeOrder code336; indexedPredecessors code336.graph) = adj336 := by
  rw [← predecessorsFrom_eq, verticesChecked336, beq_iff_eq.mp edgesChecked336]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw336)
private theorem checked336 :
    4 * codeD code336 < (Fintype.card code336.Vertex - 6) * codeC code336 :=
  MostafaFinal.strict_of_compact code336 adj336 witness336 scaled336 2
    adjChecked336.symm bfs336 scores336 margin336

private theorem key336 : MostafaFinal.ScoresOn 3 [[33, 290, 290, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code336 [33, 290, 290, 293] (Eq.refl [33, 290, 290, 293]) (by decide) (by decide +kernel) checked336


private def code337 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 2, 3, 4].get⟩
private def adj337 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 9], [1, 5, 8, 12], [2, 5], [3, 4], [2, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [3, 11]]
private def witness337 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled337 : Vector Nat 13 := #v[0, 22, 29, 67, 17, 21, 12, 14, 20, 15, 13, 17, 25]
private theorem bfs337 : bfsCheck 13 (adjData adj337) (witnessData witness337) = true := Eq.refl true
private theorem scores337 : scoresCheck 13 2 (witnessData witness337) scaled337.toList = true := Eq.refl true
private theorem margin337 : marginCheck 13 (adjData adj337) scaled337.toList = true := Eq.refl true
private def vertices337 : Vector code337.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code337.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code337.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code337.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code337.extra 3))⟩]
private def edges337 : List (code337.Vertex × code337.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code337.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code337.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code337.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code337.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code337.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code337.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code337.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code337.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code337.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code337.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code337.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code337.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code337.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code337.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code337.extra 3))⟩, Sum.inl 2)]
private theorem increasing337 : MostafaCompact.increasing (vertices337.toList.map (vertexKey code337)) = true := Eq.refl true
private theorem verticesChecked337 : (letI := codeOrder code337; vertexVector code337.Vertex) = vertices337 :=
  vertexVector_of_increasing code337 vertices337 increasing337
private theorem edgesChecked337 : ((orderedEdges code337) == edges337) = true := Eq.refl true
private theorem adjRaw337 : ((predecessorsFrom code337 vertices337 edges337).toList == adj337.toList) = true := Eq.refl true
private theorem adjChecked337 : (letI := codeOrder code337; indexedPredecessors code337.graph) = adj337 := by
  rw [← predecessorsFrom_eq, verticesChecked337, beq_iff_eq.mp edgesChecked337]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw337)
private theorem checked337 :
    4 * codeD code337 < (Fintype.card code337.Vertex - 6) * codeC code337 :=
  MostafaFinal.strict_of_compact code337 adj337 witness337 scaled337 2
    adjChecked337.symm bfs337 scores337 margin337

private theorem key337 : MostafaFinal.ScoresOn 3 [[33, 290, 291, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code337 [33, 290, 291, 292] (Eq.refl [33, 290, 291, 292]) (by decide) (by decide +kernel) checked337


private def code338 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 3, 3, 3].get⟩
private def adj338 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 10], [1, 6, 9, 12], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [3, 8], [2, 11], [10, 12], [3, 11]]
private def witness338 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 3), (2, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (5, 3), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 3), (5, 3), (0, 1), (4, 3), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 3), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled338 : Vector Nat 13 := #v[0, 66, 81, 201, 42, 48, 66, 42, 48, 66, 42, 48, 66]
private theorem bfs338 : bfsCheck 13 (adjData adj338) (witnessData witness338) = true := Eq.refl true
private theorem scores338 : scoresCheck 13 6 (witnessData witness338) scaled338.toList = true := Eq.refl true
private theorem margin338 : marginCheck 13 (adjData adj338) scaled338.toList = true := Eq.refl true
private def vertices338 : Vector code338.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code338.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code338.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code338.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code338.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code338.extra 3))⟩]
private def edges338 : List (code338.Vertex × code338.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code338.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code338.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code338.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code338.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code338.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code338.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code338.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code338.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code338.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code338.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code338.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code338.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code338.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code338.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code338.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code338.extra 3))⟩, Sum.inl 2)]
private theorem increasing338 : MostafaCompact.increasing (vertices338.toList.map (vertexKey code338)) = true := Eq.refl true
private theorem verticesChecked338 : (letI := codeOrder code338; vertexVector code338.Vertex) = vertices338 :=
  vertexVector_of_increasing code338 vertices338 increasing338
private theorem edgesChecked338 : ((orderedEdges code338) == edges338) = true := Eq.refl true
private theorem adjRaw338 : ((predecessorsFrom code338 vertices338 edges338).toList == adj338.toList) = true := Eq.refl true
private theorem adjChecked338 : (letI := codeOrder code338; indexedPredecessors code338.graph) = adj338 := by
  rw [← predecessorsFrom_eq, verticesChecked338, beq_iff_eq.mp edgesChecked338]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw338)
private theorem checked338 :
    4 * codeD code338 < (Fintype.card code338.Vertex - 6) * codeC code338 :=
  MostafaFinal.strict_of_compact code338 adj338 witness338 scaled338 6
    adjChecked338.symm bfs338 scores338 margin338

private theorem key338 : MostafaFinal.ScoresOn 3 [[33, 291, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code338 [33, 291, 291, 291] (Eq.refl [33, 291, 291, 291]) (by decide) (by decide +kernel) checked338


private def code339 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 2, 6].get⟩
private def adj339 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 6, 12], [2, 6], [4, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness339 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (3, 1), (5, 2), (4, 2), (4, 1), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 2), (4, 1), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled339 : Vector Nat 13 := #v[0, 66, 128, 120, 236, 11, 20, 78, 48, 29, 38, 66, 96]
private theorem bfs339 : bfsCheck 13 (adjData adj339) (witnessData witness339) = true := Eq.refl true
private theorem scores339 : scoresCheck 13 6 (witnessData witness339) scaled339.toList = true := Eq.refl true
private theorem margin339 : marginCheck 13 (adjData adj339) scaled339.toList = true := Eq.refl true
private def vertices339 : Vector code339.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code339.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code339.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code339.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code339.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code339.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code339.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code339.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code339.extra 3))⟩]
private def edges339 : List (code339.Vertex × code339.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code339.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code339.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code339.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code339.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code339.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code339.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code339.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code339.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code339.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code339.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code339.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code339.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code339.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code339.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code339.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code339.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code339.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code339.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code339.extra 3))⟩, Sum.inl 2)]
private theorem increasing339 : MostafaCompact.increasing (vertices339.toList.map (vertexKey code339)) = true := Eq.refl true
private theorem verticesChecked339 : (letI := codeOrder code339; vertexVector code339.Vertex) = vertices339 :=
  vertexVector_of_increasing code339 vertices339 increasing339
private theorem edgesChecked339 : ((orderedEdges code339) == edges339) = true := Eq.refl true
private theorem adjRaw339 : ((predecessorsFrom code339 vertices339 edges339).toList == adj339.toList) = true := Eq.refl true
private theorem adjChecked339 : (letI := codeOrder code339; indexedPredecessors code339.graph) = adj339 := by
  rw [← predecessorsFrom_eq, verticesChecked339, beq_iff_eq.mp edgesChecked339]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw339)
private theorem checked339 :
    4 * codeD code339 < (Fintype.card code339.Vertex - 6) * codeC code339 :=
  MostafaFinal.strict_of_compact code339 adj339 witness339 scaled339 6
    adjChecked339.symm bfs339 scores339 margin339

private theorem key339 : MostafaFinal.ScoresOn 3 [[34, 288, 290, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code339 [34, 288, 290, 294] (Eq.refl [34, 288, 290, 294]) (by decide) (by decide +kernel) checked339


private def code340 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 3, 5].get⟩
private def adj340 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 8], [1, 4], [2, 3, 7, 12], [2, 6], [5, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness340 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled340 : Vector Nat 13 := #v[0, 22, 45, 40, 81, 7, 2, 13, 21, 9, 6, 15, 27]
private theorem bfs340 : bfsCheck 13 (adjData adj340) (witnessData witness340) = true := Eq.refl true
private theorem scores340 : scoresCheck 13 2 (witnessData witness340) scaled340.toList = true := Eq.refl true
private theorem margin340 : marginCheck 13 (adjData adj340) scaled340.toList = true := Eq.refl true
private def vertices340 : Vector code340.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code340.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code340.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code340.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code340.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code340.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code340.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code340.extra 3))⟩]
private def edges340 : List (code340.Vertex × code340.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code340.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code340.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code340.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code340.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code340.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code340.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code340.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code340.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code340.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code340.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code340.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code340.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code340.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code340.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code340.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code340.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code340.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code340.extra 3))⟩, Sum.inl 2)]
private theorem increasing340 : MostafaCompact.increasing (vertices340.toList.map (vertexKey code340)) = true := Eq.refl true
private theorem verticesChecked340 : (letI := codeOrder code340; vertexVector code340.Vertex) = vertices340 :=
  vertexVector_of_increasing code340 vertices340 increasing340
private theorem edgesChecked340 : ((orderedEdges code340) == edges340) = true := Eq.refl true
private theorem adjRaw340 : ((predecessorsFrom code340 vertices340 edges340).toList == adj340.toList) = true := Eq.refl true
private theorem adjChecked340 : (letI := codeOrder code340; indexedPredecessors code340.graph) = adj340 := by
  rw [← predecessorsFrom_eq, verticesChecked340, beq_iff_eq.mp edgesChecked340]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw340)
private theorem checked340 :
    4 * codeD code340 < (Fintype.card code340.Vertex - 6) * codeC code340 :=
  MostafaFinal.strict_of_compact code340 adj340 witness340 scaled340 2
    adjChecked340.symm bfs340 scores340 margin340

private theorem key340 : MostafaFinal.ScoresOn 3 [[34, 288, 291, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code340 [34, 288, 291, 293] (Eq.refl [34, 288, 291, 293]) (by decide) (by decide +kernel) checked340


private def code341 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 4, 4].get⟩
private def adj341 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 9], [1, 4], [2, 3, 8, 12], [2, 6], [5, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [4, 11]]
private def witness341 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled341 : Vector Nat 13 := #v[0, 66, 140, 120, 248, 45, 17, 26, 63, 45, 17, 26, 63]
private theorem bfs341 : bfsCheck 13 (adjData adj341) (witnessData witness341) = true := Eq.refl true
private theorem scores341 : scoresCheck 13 6 (witnessData witness341) scaled341.toList = true := Eq.refl true
private theorem margin341 : marginCheck 13 (adjData adj341) scaled341.toList = true := Eq.refl true
private def vertices341 : Vector code341.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code341.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code341.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code341.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code341.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code341.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code341.extra 3))⟩]
private def edges341 : List (code341.Vertex × code341.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code341.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code341.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code341.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code341.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code341.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code341.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code341.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code341.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code341.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code341.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code341.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code341.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code341.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code341.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code341.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code341.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code341.extra 3))⟩, Sum.inl 2)]
private theorem increasing341 : MostafaCompact.increasing (vertices341.toList.map (vertexKey code341)) = true := Eq.refl true
private theorem verticesChecked341 : (letI := codeOrder code341; vertexVector code341.Vertex) = vertices341 :=
  vertexVector_of_increasing code341 vertices341 increasing341
private theorem edgesChecked341 : ((orderedEdges code341) == edges341) = true := Eq.refl true
private theorem adjRaw341 : ((predecessorsFrom code341 vertices341 edges341).toList == adj341.toList) = true := Eq.refl true
private theorem adjChecked341 : (letI := codeOrder code341; indexedPredecessors code341.graph) = adj341 := by
  rw [← predecessorsFrom_eq, verticesChecked341, beq_iff_eq.mp edgesChecked341]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw341)
private theorem checked341 :
    4 * codeD code341 < (Fintype.card code341.Vertex - 6) * codeC code341 :=
  MostafaFinal.strict_of_compact code341 adj341 witness341 scaled341 6
    adjChecked341.symm bfs341 scores341 margin341

private theorem key341 : MostafaFinal.ScoresOn 3 [[34, 288, 292, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code341 [34, 288, 292, 292] (Eq.refl [34, 288, 292, 292]) (by decide) (by decide +kernel) checked341


private def code342 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 1, 6].get⟩
private def adj342 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 6, 7], [1, 4], [3, 5, 6, 12], [2, 4], [2, 4], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness342 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (6, 2), (7, 2), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(7, 2), (6, 2), (2, 1), (5, 2), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled342 : Vector Nat 13 := #v[0, 22, 31, 40, 73, 15, 15, 22, 14, 12, 18, 26, 34]
private theorem bfs342 : bfsCheck 13 (adjData adj342) (witnessData witness342) = true := Eq.refl true
private theorem scores342 : scoresCheck 13 2 (witnessData witness342) scaled342.toList = true := Eq.refl true
private theorem margin342 : marginCheck 13 (adjData adj342) scaled342.toList = true := Eq.refl true
private def vertices342 : Vector code342.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code342.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code342.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code342.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code342.extra 3))⟩]
private def edges342 : List (code342.Vertex × code342.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code342.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code342.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code342.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code342.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code342.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code342.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code342.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code342.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code342.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code342.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code342.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code342.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code342.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code342.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code342.extra 3))⟩, Sum.inl 2)]
private theorem increasing342 : MostafaCompact.increasing (vertices342.toList.map (vertexKey code342)) = true := Eq.refl true
private theorem verticesChecked342 : (letI := codeOrder code342; vertexVector code342.Vertex) = vertices342 :=
  vertexVector_of_increasing code342 vertices342 increasing342
private theorem edgesChecked342 : ((orderedEdges code342) == edges342) = true := Eq.refl true
private theorem adjRaw342 : ((predecessorsFrom code342 vertices342 edges342).toList == adj342.toList) = true := Eq.refl true
private theorem adjChecked342 : (letI := codeOrder code342; indexedPredecessors code342.graph) = adj342 := by
  rw [← predecessorsFrom_eq, verticesChecked342, beq_iff_eq.mp edgesChecked342]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw342)
private theorem checked342 :
    4 * codeD code342 < (Fintype.card code342.Vertex - 6) * codeC code342 :=
  MostafaFinal.strict_of_compact code342 adj342 witness342 scaled342 2
    adjChecked342.symm bfs342 scores342 margin342

private theorem key342 : MostafaFinal.ScoresOn 3 [[34, 289, 289, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code342 [34, 289, 289, 294] (Eq.refl [34, 289, 289, 294]) (by decide) (by decide +kernel) checked342


private def code343 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 2, 5].get⟩
private def adj343 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 6, 8], [1, 4], [3, 5, 7, 12], [2, 4], [2, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness343 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (2, 1), (5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled343 : Vector Nat 13 := #v[0, 22, 30, 40, 75, 24, 6, 12, 18, 11, 12, 20, 30]
private theorem bfs343 : bfsCheck 13 (adjData adj343) (witnessData witness343) = true := Eq.refl true
private theorem scores343 : scoresCheck 13 2 (witnessData witness343) scaled343.toList = true := Eq.refl true
private theorem margin343 : marginCheck 13 (adjData adj343) scaled343.toList = true := Eq.refl true
private def vertices343 : Vector code343.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code343.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code343.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code343.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code343.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code343.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code343.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code343.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code343.extra 3))⟩]
private def edges343 : List (code343.Vertex × code343.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code343.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code343.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code343.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code343.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code343.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code343.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code343.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code343.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code343.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code343.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code343.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code343.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code343.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code343.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code343.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code343.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code343.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code343.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code343.extra 3))⟩, Sum.inl 2)]
private theorem increasing343 : MostafaCompact.increasing (vertices343.toList.map (vertexKey code343)) = true := Eq.refl true
private theorem verticesChecked343 : (letI := codeOrder code343; vertexVector code343.Vertex) = vertices343 :=
  vertexVector_of_increasing code343 vertices343 increasing343
private theorem edgesChecked343 : ((orderedEdges code343) == edges343) = true := Eq.refl true
private theorem adjRaw343 : ((predecessorsFrom code343 vertices343 edges343).toList == adj343.toList) = true := Eq.refl true
private theorem adjChecked343 : (letI := codeOrder code343; indexedPredecessors code343.graph) = adj343 := by
  rw [← predecessorsFrom_eq, verticesChecked343, beq_iff_eq.mp edgesChecked343]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw343)
private theorem checked343 :
    4 * codeD code343 < (Fintype.card code343.Vertex - 6) * codeC code343 :=
  MostafaFinal.strict_of_compact code343 adj343 witness343 scaled343 2
    adjChecked343.symm bfs343 scores343 margin343

private theorem key343 : MostafaFinal.ScoresOn 3 [[34, 289, 290, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code343 [34, 289, 290, 293] (Eq.refl [34, 289, 290, 293]) (by decide) (by decide +kernel) checked343


private def code344 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 3, 4].get⟩
private def adj344 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 6, 9], [1, 4], [3, 5, 8, 12], [2, 4], [2, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [4, 11]]
private def witness344 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 2), (5, 1), (4, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled344 : Vector Nat 13 := #v[0, 22, 32, 40, 77, 25, 9, 9, 18, 12, 8, 14, 24]
private theorem bfs344 : bfsCheck 13 (adjData adj344) (witnessData witness344) = true := Eq.refl true
private theorem scores344 : scoresCheck 13 2 (witnessData witness344) scaled344.toList = true := Eq.refl true
private theorem margin344 : marginCheck 13 (adjData adj344) scaled344.toList = true := Eq.refl true
private def vertices344 : Vector code344.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code344.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code344.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code344.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code344.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code344.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code344.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code344.extra 3))⟩]
private def edges344 : List (code344.Vertex × code344.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code344.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code344.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code344.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code344.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code344.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code344.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code344.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code344.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code344.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code344.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code344.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code344.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code344.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code344.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code344.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code344.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code344.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code344.extra 3))⟩, Sum.inl 2)]
private theorem increasing344 : MostafaCompact.increasing (vertices344.toList.map (vertexKey code344)) = true := Eq.refl true
private theorem verticesChecked344 : (letI := codeOrder code344; vertexVector code344.Vertex) = vertices344 :=
  vertexVector_of_increasing code344 vertices344 increasing344
private theorem edgesChecked344 : ((orderedEdges code344) == edges344) = true := Eq.refl true
private theorem adjRaw344 : ((predecessorsFrom code344 vertices344 edges344).toList == adj344.toList) = true := Eq.refl true
private theorem adjChecked344 : (letI := codeOrder code344; indexedPredecessors code344.graph) = adj344 := by
  rw [← predecessorsFrom_eq, verticesChecked344, beq_iff_eq.mp edgesChecked344]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw344)
private theorem checked344 :
    4 * codeD code344 < (Fintype.card code344.Vertex - 6) * codeC code344 :=
  MostafaFinal.strict_of_compact code344 adj344 witness344 scaled344 2
    adjChecked344.symm bfs344 scores344 margin344

private theorem key344 : MostafaFinal.ScoresOn 3 [[34, 289, 291, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code344 [34, 289, 291, 292] (Eq.refl [34, 289, 291, 292]) (by decide) (by decide +kernel) checked344


private def code345 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 2, 2, 4].get⟩
private def adj345 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 9], [1, 4], [3, 6, 8, 12], [2, 6], [4, 5], [2, 8], [4, 7], [2, 10], [9, 11], [10, 12], [4, 11]]
private def witness345 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1), (4, 1), (7, 3), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 3), (6, 3), (1, 1), (5, 3), (4, 3), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled345 : Vector Nat 13 := #v[0, 66, 76, 120, 226, 40, 58, 40, 58, 38, 34, 52, 80]
private theorem bfs345 : bfsCheck 13 (adjData adj345) (witnessData witness345) = true := Eq.refl true
private theorem scores345 : scoresCheck 13 6 (witnessData witness345) scaled345.toList = true := Eq.refl true
private theorem margin345 : marginCheck 13 (adjData adj345) scaled345.toList = true := Eq.refl true
private def vertices345 : Vector code345.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code345.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code345.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code345.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code345.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code345.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code345.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code345.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code345.extra 3))⟩]
private def edges345 : List (code345.Vertex × code345.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code345.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code345.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code345.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code345.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code345.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code345.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code345.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code345.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code345.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code345.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code345.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code345.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code345.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code345.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code345.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code345.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code345.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code345.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code345.extra 3))⟩, Sum.inl 2)]
private theorem increasing345 : MostafaCompact.increasing (vertices345.toList.map (vertexKey code345)) = true := Eq.refl true
private theorem verticesChecked345 : (letI := codeOrder code345; vertexVector code345.Vertex) = vertices345 :=
  vertexVector_of_increasing code345 vertices345 increasing345
private theorem edgesChecked345 : ((orderedEdges code345) == edges345) = true := Eq.refl true
private theorem adjRaw345 : ((predecessorsFrom code345 vertices345 edges345).toList == adj345.toList) = true := Eq.refl true
private theorem adjChecked345 : (letI := codeOrder code345; indexedPredecessors code345.graph) = adj345 := by
  rw [← predecessorsFrom_eq, verticesChecked345, beq_iff_eq.mp edgesChecked345]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw345)
private theorem checked345 :
    4 * codeD code345 < (Fintype.card code345.Vertex - 6) * codeC code345 :=
  MostafaFinal.strict_of_compact code345 adj345 witness345 scaled345 6
    adjChecked345.symm bfs345 scores345 margin345

private theorem key345 : MostafaFinal.ScoresOn 3 [[34, 290, 290, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code345 [34, 290, 290, 292] (Eq.refl [34, 290, 290, 292]) (by decide) (by decide +kernel) checked345

def keys : List (List ℕ) := [[33, 288, 291, 294],
  [33, 288, 292, 293],
  [33, 289, 289, 295],
  [33, 289, 290, 294],
  [33, 289, 291, 293],
  [33, 289, 292, 292],
  [33, 290, 290, 293],
  [33, 290, 291, 292],
  [33, 291, 291, 291],
  [34, 288, 290, 294],
  [34, 288, 291, 293],
  [34, 288, 292, 292],
  [34, 289, 289, 294],
  [34, 289, 290, 293],
  [34, 289, 291, 292],
  [34, 290, 290, 292]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key330, MostafaFinal.scoresOn_append.mpr
        ⟨key331, MostafaFinal.scoresOn_append.mpr
          ⟨key332, MostafaFinal.scoresOn_append.mpr
            ⟨key333, MostafaFinal.scoresOn_append.mpr
              ⟨key334, MostafaFinal.scoresOn_append.mpr
                ⟨key335, MostafaFinal.scoresOn_append.mpr
                  ⟨key336, MostafaFinal.scoresOn_append.mpr
                    ⟨key337, MostafaFinal.scoresOn_append.mpr
                      ⟨key338, MostafaFinal.scoresOn_append.mpr
                        ⟨key339, MostafaFinal.scoresOn_append.mpr
                          ⟨key340, MostafaFinal.scoresOn_append.mpr
                            ⟨key341, MostafaFinal.scoresOn_append.mpr
                              ⟨key342, MostafaFinal.scoresOn_append.mpr
                                ⟨key343, MostafaFinal.scoresOn_append.mpr
                                  ⟨key344, key345⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At330N16
