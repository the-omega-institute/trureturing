/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At74N16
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
namespace Orbit3At74N16

private def code74 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 2, 5].get⟩
private def adj74 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 5], [4, 6, 7, 11], [2, 3], [2, 6], [3, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness74 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled74 : Vector Nat 12 := #v[0, 20, 38, 66, 36, 6, 12, 22, 10, 4, 10, 22]
private theorem bfs74 : bfsCheck 12 (adjData adj74) (witnessData witness74) = true := Eq.refl true
private theorem scores74 : scoresCheck 12 2 (witnessData witness74) scaled74.toList = true := Eq.refl true
private theorem margin74 : marginCheck 12 (adjData adj74) scaled74.toList = true := Eq.refl true
private def vertices74 : Vector code74.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code74.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code74.extra 3))⟩]
private def edges74 : List (code74.Vertex × code74.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code74.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code74.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code74.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inl 2)]
private theorem increasing74 : MostafaCompact.increasing (vertices74.toList.map (vertexKey code74)) = true := Eq.refl true
private theorem verticesChecked74 : (letI := codeOrder code74; vertexVector code74.Vertex) = vertices74 :=
  vertexVector_of_increasing code74 vertices74 increasing74
private theorem edgesChecked74 : ((orderedEdges code74) == edges74) = true := Eq.refl true
private theorem adjRaw74 : ((predecessorsFrom code74 vertices74 edges74).toList == adj74.toList) = true := Eq.refl true
private theorem adjChecked74 : (letI := codeOrder code74; indexedPredecessors code74.graph) = adj74 := by
  rw [← predecessorsFrom_eq, verticesChecked74, beq_iff_eq.mp edgesChecked74]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw74)
private theorem checked74 :
    4 * codeD code74 < (Fintype.card code74.Vertex - 6) * codeC code74 :=
  MostafaFinal.strict_of_compact code74 adj74 witness74 scaled74 2
    adjChecked74.symm bfs74 scores74 margin74

private theorem key74 : MostafaFinal.ScoresOn 3 [[17, 289, 290, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code74 [17, 289, 290, 549] (Eq.refl [17, 289, 290, 549]) (by decide) (by decide +kernel) checked74


private def code75 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 3, 4].get⟩
private def adj75 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 5], [4, 7, 8, 11], [2, 3], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [9, 11], [3, 10]]
private def witness75 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled75 : Vector Nat 12 := #v[0, 20, 44, 64, 38, 10, 10, 16, 16, 2, 2, 16]
private theorem bfs75 : bfsCheck 12 (adjData adj75) (witnessData witness75) = true := Eq.refl true
private theorem scores75 : scoresCheck 12 2 (witnessData witness75) scaled75.toList = true := Eq.refl true
private theorem margin75 : marginCheck 12 (adjData adj75) scaled75.toList = true := Eq.refl true
private def vertices75 : Vector code75.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code75.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code75.extra 3))⟩]
private def edges75 : List (code75.Vertex × code75.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code75.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code75.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code75.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code75.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inl 2)]
private theorem increasing75 : MostafaCompact.increasing (vertices75.toList.map (vertexKey code75)) = true := Eq.refl true
private theorem verticesChecked75 : (letI := codeOrder code75; vertexVector code75.Vertex) = vertices75 :=
  vertexVector_of_increasing code75 vertices75 increasing75
private theorem edgesChecked75 : ((orderedEdges code75) == edges75) = true := Eq.refl true
private theorem adjRaw75 : ((predecessorsFrom code75 vertices75 edges75).toList == adj75.toList) = true := Eq.refl true
private theorem adjChecked75 : (letI := codeOrder code75; indexedPredecessors code75.graph) = adj75 := by
  rw [← predecessorsFrom_eq, verticesChecked75, beq_iff_eq.mp edgesChecked75]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw75)
private theorem checked75 :
    4 * codeD code75 < (Fintype.card code75.Vertex - 6) * codeC code75 :=
  MostafaFinal.strict_of_compact code75 adj75 witness75 scaled75 2
    adjChecked75.symm bfs75 scores75 margin75

private theorem key75 : MostafaFinal.ScoresOn 3 [[17, 289, 291, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code75 [17, 289, 291, 548] (Eq.refl [17, 289, 291, 548]) (by decide) (by decide +kernel) checked75


private def code76 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 4, 3].get⟩
private def adj76 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 5], [4, 8, 9, 11], [2, 3], [2, 6], [5, 7], [6, 8], [3, 7], [3, 10], [9, 11], [3, 10]]
private def witness76 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled76 : Vector Nat 12 := #v[0, 20, 48, 59, 38, 14, 10, 12, 18, 9, 1, 9]
private theorem bfs76 : bfsCheck 12 (adjData adj76) (witnessData witness76) = true := Eq.refl true
private theorem scores76 : scoresCheck 12 2 (witnessData witness76) scaled76.toList = true := Eq.refl true
private theorem margin76 : marginCheck 12 (adjData adj76) scaled76.toList = true := Eq.refl true
private def vertices76 : Vector code76.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code76.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩]
private def edges76 : List (code76.Vertex × code76.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code76.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code76.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code76.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code76.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code76.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inl 2)]
private theorem increasing76 : MostafaCompact.increasing (vertices76.toList.map (vertexKey code76)) = true := Eq.refl true
private theorem verticesChecked76 : (letI := codeOrder code76; vertexVector code76.Vertex) = vertices76 :=
  vertexVector_of_increasing code76 vertices76 increasing76
private theorem edgesChecked76 : ((orderedEdges code76) == edges76) = true := Eq.refl true
private theorem adjRaw76 : ((predecessorsFrom code76 vertices76 edges76).toList == adj76.toList) = true := Eq.refl true
private theorem adjChecked76 : (letI := codeOrder code76; indexedPredecessors code76.graph) = adj76 := by
  rw [← predecessorsFrom_eq, verticesChecked76, beq_iff_eq.mp edgesChecked76]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw76)
private theorem checked76 :
    4 * codeD code76 < (Fintype.card code76.Vertex - 6) * codeC code76 :=
  MostafaFinal.strict_of_compact code76 adj76 witness76 scaled76 2
    adjChecked76.symm bfs76 scores76 margin76

private theorem key76 : MostafaFinal.ScoresOn 3 [[17, 289, 292, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code76 [17, 289, 292, 547] (Eq.refl [17, 289, 292, 547]) (by decide) (by decide +kernel) checked76


private def code77 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 2, 2, 4].get⟩
private def adj77 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [5, 7, 8, 11], [2, 5], [3, 4], [2, 7], [3, 6], [3, 9], [8, 10], [9, 11], [3, 10]]
private def witness77 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled77 : Vector Nat 12 := #v[0, 20, 40, 62, 22, 26, 22, 26, 16, 2, 2, 16]
private theorem bfs77 : bfsCheck 12 (adjData adj77) (witnessData witness77) = true := Eq.refl true
private theorem scores77 : scoresCheck 12 2 (witnessData witness77) scaled77.toList = true := Eq.refl true
private theorem margin77 : marginCheck 12 (adjData adj77) scaled77.toList = true := Eq.refl true
private def vertices77 : Vector code77.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code77.extra 3))⟩]
private def edges77 : List (code77.Vertex × code77.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code77.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code77.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code77.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code77.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code77.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inl 2)]
private theorem increasing77 : MostafaCompact.increasing (vertices77.toList.map (vertexKey code77)) = true := Eq.refl true
private theorem verticesChecked77 : (letI := codeOrder code77; vertexVector code77.Vertex) = vertices77 :=
  vertexVector_of_increasing code77 vertices77 increasing77
private theorem edgesChecked77 : ((orderedEdges code77) == edges77) = true := Eq.refl true
private theorem adjRaw77 : ((predecessorsFrom code77 vertices77 edges77).toList == adj77.toList) = true := Eq.refl true
private theorem adjChecked77 : (letI := codeOrder code77; indexedPredecessors code77.graph) = adj77 := by
  rw [← predecessorsFrom_eq, verticesChecked77, beq_iff_eq.mp edgesChecked77]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw77)
private theorem checked77 :
    4 * codeD code77 < (Fintype.card code77.Vertex - 6) * codeC code77 :=
  MostafaFinal.strict_of_compact code77 adj77 witness77 scaled77 2
    adjChecked77.symm bfs77 scores77 margin77

private theorem key77 : MostafaFinal.ScoresOn 3 [[17, 290, 290, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code77 [17, 290, 290, 548] (Eq.refl [17, 290, 290, 548]) (by decide) (by decide +kernel) checked77


private def code78 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 2, 3, 3].get⟩
private def adj78 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [5, 8, 9, 11], [2, 5], [3, 4], [2, 7], [6, 8], [3, 7], [3, 10], [9, 11], [3, 10]]
private def witness78 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled78 : Vector Nat 12 := #v[0, 20, 42, 55, 32, 34, 14, 16, 18, 9, 1, 9]
private theorem bfs78 : bfsCheck 12 (adjData adj78) (witnessData witness78) = true := Eq.refl true
private theorem scores78 : scoresCheck 12 2 (witnessData witness78) scaled78.toList = true := Eq.refl true
private theorem margin78 : marginCheck 12 (adjData adj78) scaled78.toList = true := Eq.refl true
private def vertices78 : Vector code78.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code78.extra 3))⟩]
private def edges78 : List (code78.Vertex × code78.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code78.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code78.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code78.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inl 2)]
private theorem increasing78 : MostafaCompact.increasing (vertices78.toList.map (vertexKey code78)) = true := Eq.refl true
private theorem verticesChecked78 : (letI := codeOrder code78; vertexVector code78.Vertex) = vertices78 :=
  vertexVector_of_increasing code78 vertices78 increasing78
private theorem edgesChecked78 : ((orderedEdges code78) == edges78) = true := Eq.refl true
private theorem adjRaw78 : ((predecessorsFrom code78 vertices78 edges78).toList == adj78.toList) = true := Eq.refl true
private theorem adjChecked78 : (letI := codeOrder code78; indexedPredecessors code78.graph) = adj78 := by
  rw [← predecessorsFrom_eq, verticesChecked78, beq_iff_eq.mp edgesChecked78]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw78)
private theorem checked78 :
    4 * codeD code78 < (Fintype.card code78.Vertex - 6) * codeC code78 :=
  MostafaFinal.strict_of_compact code78 adj78 witness78 scaled78 2
    adjChecked78.symm bfs78 scores78 margin78

private theorem key78 : MostafaFinal.ScoresOn 3 [[17, 290, 291, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code78 [17, 290, 291, 547] (Eq.refl [17, 290, 291, 547]) (by decide) (by decide +kernel) checked78


private def code79 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 2, 5].get⟩
private def adj79 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7, 11], [2, 6], [4, 5], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]
private def witness79 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 4), (4, 2), (3, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (5, 4), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled79 : Vector Nat 12 := #v[0, 40, 108, 72, 136, 8, 12, 44, 20, 8, 20, 44]
private theorem bfs79 : bfsCheck 12 (adjData adj79) (witnessData witness79) = true := Eq.refl true
private theorem scores79 : scoresCheck 12 4 (witnessData witness79) scaled79.toList = true := Eq.refl true
private theorem margin79 : marginCheck 12 (adjData adj79) scaled79.toList = true := Eq.refl true
private def vertices79 : Vector code79.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code79.extra 3))⟩]
private def edges79 : List (code79.Vertex × code79.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code79.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inl 2)]
private theorem increasing79 : MostafaCompact.increasing (vertices79.toList.map (vertexKey code79)) = true := Eq.refl true
private theorem verticesChecked79 : (letI := codeOrder code79; vertexVector code79.Vertex) = vertices79 :=
  vertexVector_of_increasing code79 vertices79 increasing79
private theorem edgesChecked79 : ((orderedEdges code79) == edges79) = true := Eq.refl true
private theorem adjRaw79 : ((predecessorsFrom code79 vertices79 edges79).toList == adj79.toList) = true := Eq.refl true
private theorem adjChecked79 : (letI := codeOrder code79; indexedPredecessors code79.graph) = adj79 := by
  rw [← predecessorsFrom_eq, verticesChecked79, beq_iff_eq.mp edgesChecked79]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw79)
private theorem checked79 :
    4 * codeD code79 < (Fintype.card code79.Vertex - 6) * codeC code79 :=
  MostafaFinal.strict_of_compact code79 adj79 witness79 scaled79 4
    adjChecked79.symm bfs79 scores79 margin79

private theorem key79 : MostafaFinal.ScoresOn 3 [[18, 288, 290, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code79 [18, 288, 290, 549] (Eq.refl [18, 288, 290, 549]) (by decide) (by decide +kernel) checked79


private def code80 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 3, 4].get⟩
private def adj80 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 7, 8, 11], [2, 6], [5, 7], [4, 6], [4, 9], [8, 10], [9, 11], [4, 10]]
private def witness80 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled80 : Vector Nat 12 := #v[0, 10, 29, 18, 33, 4, 1, 5, 8, 1, 1, 8]
private theorem bfs80 : bfsCheck 12 (adjData adj80) (witnessData witness80) = true := Eq.refl true
private theorem scores80 : scoresCheck 12 1 (witnessData witness80) scaled80.toList = true := Eq.refl true
private theorem margin80 : marginCheck 12 (adjData adj80) scaled80.toList = true := Eq.refl true
private def vertices80 : Vector code80.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code80.extra 3))⟩]
private def edges80 : List (code80.Vertex × code80.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code80.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code80.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code80.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code80.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code80.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inl 2)]
private theorem increasing80 : MostafaCompact.increasing (vertices80.toList.map (vertexKey code80)) = true := Eq.refl true
private theorem verticesChecked80 : (letI := codeOrder code80; vertexVector code80.Vertex) = vertices80 :=
  vertexVector_of_increasing code80 vertices80 increasing80
private theorem edgesChecked80 : ((orderedEdges code80) == edges80) = true := Eq.refl true
private theorem adjRaw80 : ((predecessorsFrom code80 vertices80 edges80).toList == adj80.toList) = true := Eq.refl true
private theorem adjChecked80 : (letI := codeOrder code80; indexedPredecessors code80.graph) = adj80 := by
  rw [← predecessorsFrom_eq, verticesChecked80, beq_iff_eq.mp edgesChecked80]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw80)
private theorem checked80 :
    4 * codeD code80 < (Fintype.card code80.Vertex - 6) * codeC code80 :=
  MostafaFinal.strict_of_compact code80 adj80 witness80 scaled80 1
    adjChecked80.symm bfs80 scores80 margin80

private theorem key80 : MostafaFinal.ScoresOn 3 [[18, 288, 291, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code80 [18, 288, 291, 548] (Eq.refl [18, 288, 291, 548]) (by decide) (by decide +kernel) checked80


private def code81 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 4, 3].get⟩
private def adj81 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 8, 9, 11], [2, 6], [5, 7], [6, 8], [4, 7], [4, 10], [9, 11], [4, 10]]
private def witness81 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (5, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled81 : Vector Nat 12 := #v[0, 40, 122, 72, 124, 32, 14, 14, 32, 18, 2, 18]
private theorem bfs81 : bfsCheck 12 (adjData adj81) (witnessData witness81) = true := Eq.refl true
private theorem scores81 : scoresCheck 12 4 (witnessData witness81) scaled81.toList = true := Eq.refl true
private theorem margin81 : marginCheck 12 (adjData adj81) scaled81.toList = true := Eq.refl true
private def vertices81 : Vector code81.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code81.extra 3))⟩]
private def edges81 : List (code81.Vertex × code81.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code81.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code81.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code81.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inl 2)]
private theorem increasing81 : MostafaCompact.increasing (vertices81.toList.map (vertexKey code81)) = true := Eq.refl true
private theorem verticesChecked81 : (letI := codeOrder code81; vertexVector code81.Vertex) = vertices81 :=
  vertexVector_of_increasing code81 vertices81 increasing81
private theorem edgesChecked81 : ((orderedEdges code81) == edges81) = true := Eq.refl true
private theorem adjRaw81 : ((predecessorsFrom code81 vertices81 edges81).toList == adj81.toList) = true := Eq.refl true
private theorem adjChecked81 : (letI := codeOrder code81; indexedPredecessors code81.graph) = adj81 := by
  rw [← predecessorsFrom_eq, verticesChecked81, beq_iff_eq.mp edgesChecked81]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw81)
private theorem checked81 :
    4 * codeD code81 < (Fintype.card code81.Vertex - 6) * codeC code81 :=
  MostafaFinal.strict_of_compact code81 adj81 witness81 scaled81 4
    adjChecked81.symm bfs81 scores81 margin81

private theorem key81 : MostafaFinal.ScoresOn 3 [[18, 288, 292, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code81 [18, 288, 292, 547] (Eq.refl [18, 288, 292, 547]) (by decide) (by decide +kernel) checked81


private def code82 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 1, 5].get⟩
private def adj82 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 6, 7, 11], [2, 4], [2, 4], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]
private def witness82 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (4, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 4), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 4), (7, 4), (5, 4), (6, 4), (3, 2), (4, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled82 : Vector Nat 12 := #v[0, 40, 98, 72, 130, 48, 48, 44, 20, 8, 20, 44]
private theorem bfs82 : bfsCheck 12 (adjData adj82) (witnessData witness82) = true := Eq.refl true
private theorem scores82 : scoresCheck 12 4 (witnessData witness82) scaled82.toList = true := Eq.refl true
private theorem margin82 : marginCheck 12 (adjData adj82) scaled82.toList = true := Eq.refl true
private def vertices82 : Vector code82.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code82.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code82.extra 3))⟩]
private def edges82 : List (code82.Vertex × code82.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code82.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code82.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code82.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code82.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code82.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code82.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code82.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code82.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inl 2)]
private theorem increasing82 : MostafaCompact.increasing (vertices82.toList.map (vertexKey code82)) = true := Eq.refl true
private theorem verticesChecked82 : (letI := codeOrder code82; vertexVector code82.Vertex) = vertices82 :=
  vertexVector_of_increasing code82 vertices82 increasing82
private theorem edgesChecked82 : ((orderedEdges code82) == edges82) = true := Eq.refl true
private theorem adjRaw82 : ((predecessorsFrom code82 vertices82 edges82).toList == adj82.toList) = true := Eq.refl true
private theorem adjChecked82 : (letI := codeOrder code82; indexedPredecessors code82.graph) = adj82 := by
  rw [← predecessorsFrom_eq, verticesChecked82, beq_iff_eq.mp edgesChecked82]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw82)
private theorem checked82 :
    4 * codeD code82 < (Fintype.card code82.Vertex - 6) * codeC code82 :=
  MostafaFinal.strict_of_compact code82 adj82 witness82 scaled82 4
    adjChecked82.symm bfs82 scores82 margin82

private theorem key82 : MostafaFinal.ScoresOn 3 [[18, 289, 289, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code82 [18, 289, 289, 549] (Eq.refl [18, 289, 289, 549]) (by decide) (by decide +kernel) checked82


private def code83 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 2, 4].get⟩
private def adj83 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 7, 8, 11], [2, 4], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [4, 10]]
private def witness83 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled83 : Vector Nat 12 := #v[0, 10, 25, 18, 30, 20, 4, 5, 8, 1, 1, 8]
private theorem bfs83 : bfsCheck 12 (adjData adj83) (witnessData witness83) = true := Eq.refl true
private theorem scores83 : scoresCheck 12 1 (witnessData witness83) scaled83.toList = true := Eq.refl true
private theorem margin83 : marginCheck 12 (adjData adj83) scaled83.toList = true := Eq.refl true
private def vertices83 : Vector code83.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code83.extra 3))⟩]
private def edges83 : List (code83.Vertex × code83.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code83.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code83.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code83.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code83.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code83.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code83.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inl 2)]
private theorem increasing83 : MostafaCompact.increasing (vertices83.toList.map (vertexKey code83)) = true := Eq.refl true
private theorem verticesChecked83 : (letI := codeOrder code83; vertexVector code83.Vertex) = vertices83 :=
  vertexVector_of_increasing code83 vertices83 increasing83
private theorem edgesChecked83 : ((orderedEdges code83) == edges83) = true := Eq.refl true
private theorem adjRaw83 : ((predecessorsFrom code83 vertices83 edges83).toList == adj83.toList) = true := Eq.refl true
private theorem adjChecked83 : (letI := codeOrder code83; indexedPredecessors code83.graph) = adj83 := by
  rw [← predecessorsFrom_eq, verticesChecked83, beq_iff_eq.mp edgesChecked83]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw83)
private theorem checked83 :
    4 * codeD code83 < (Fintype.card code83.Vertex - 6) * codeC code83 :=
  MostafaFinal.strict_of_compact code83 adj83 witness83 scaled83 1
    adjChecked83.symm bfs83 scores83 margin83

private theorem key83 : MostafaFinal.ScoresOn 3 [[18, 289, 290, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code83 [18, 289, 290, 548] (Eq.refl [18, 289, 290, 548]) (by decide) (by decide +kernel) checked83


private def code84 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 3, 3].get⟩
private def adj84 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 8, 9, 11], [2, 4], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [4, 10]]
private def witness84 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (5, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled84 : Vector Nat 12 := #v[0, 40, 110, 72, 112, 80, 26, 20, 26, 18, 2, 18]
private theorem bfs84 : bfsCheck 12 (adjData adj84) (witnessData witness84) = true := Eq.refl true
private theorem scores84 : scoresCheck 12 4 (witnessData witness84) scaled84.toList = true := Eq.refl true
private theorem margin84 : marginCheck 12 (adjData adj84) scaled84.toList = true := Eq.refl true
private def vertices84 : Vector code84.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code84.extra 3))⟩]
private def edges84 : List (code84.Vertex × code84.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code84.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code84.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code84.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code84.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code84.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inl 2)]
private theorem increasing84 : MostafaCompact.increasing (vertices84.toList.map (vertexKey code84)) = true := Eq.refl true
private theorem verticesChecked84 : (letI := codeOrder code84; vertexVector code84.Vertex) = vertices84 :=
  vertexVector_of_increasing code84 vertices84 increasing84
private theorem edgesChecked84 : ((orderedEdges code84) == edges84) = true := Eq.refl true
private theorem adjRaw84 : ((predecessorsFrom code84 vertices84 edges84).toList == adj84.toList) = true := Eq.refl true
private theorem adjChecked84 : (letI := codeOrder code84; indexedPredecessors code84.graph) = adj84 := by
  rw [← predecessorsFrom_eq, verticesChecked84, beq_iff_eq.mp edgesChecked84]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw84)
private theorem checked84 :
    4 * codeD code84 < (Fintype.card code84.Vertex - 6) * codeC code84 :=
  MostafaFinal.strict_of_compact code84 adj84 witness84 scaled84 4
    adjChecked84.symm bfs84 scores84 margin84

private theorem key84 : MostafaFinal.ScoresOn 3 [[18, 289, 291, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code84 [18, 289, 291, 547] (Eq.refl [18, 289, 291, 547]) (by decide) (by decide +kernel) checked84


private def code85 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 2, 2, 3].get⟩
private def adj85 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [6, 8, 9, 11], [2, 6], [4, 5], [2, 8], [4, 7], [4, 10], [9, 11], [4, 10]]
private def witness85 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (4, 1), (5, 1), (4, 1), (5, 1), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (6, 2), (7, 4), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (5, 4), (6, 4), (2, 2), (4, 2), (3, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled85 : Vector Nat 12 := #v[0, 40, 104, 72, 106, 50, 50, 50, 50, 18, 2, 18]
private theorem bfs85 : bfsCheck 12 (adjData adj85) (witnessData witness85) = true := Eq.refl true
private theorem scores85 : scoresCheck 12 4 (witnessData witness85) scaled85.toList = true := Eq.refl true
private theorem margin85 : marginCheck 12 (adjData adj85) scaled85.toList = true := Eq.refl true
private def vertices85 : Vector code85.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code85.extra 3))⟩]
private def edges85 : List (code85.Vertex × code85.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code85.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code85.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code85.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inl 2)]
private theorem increasing85 : MostafaCompact.increasing (vertices85.toList.map (vertexKey code85)) = true := Eq.refl true
private theorem verticesChecked85 : (letI := codeOrder code85; vertexVector code85.Vertex) = vertices85 :=
  vertexVector_of_increasing code85 vertices85 increasing85
private theorem edgesChecked85 : ((orderedEdges code85) == edges85) = true := Eq.refl true
private theorem adjRaw85 : ((predecessorsFrom code85 vertices85 edges85).toList == adj85.toList) = true := Eq.refl true
private theorem adjChecked85 : (letI := codeOrder code85; indexedPredecessors code85.graph) = adj85 := by
  rw [← predecessorsFrom_eq, verticesChecked85, beq_iff_eq.mp edgesChecked85]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw85)
private theorem checked85 :
    4 * codeD code85 < (Fintype.card code85.Vertex - 6) * codeC code85 :=
  MostafaFinal.strict_of_compact code85 adj85 witness85 scaled85 4
    adjChecked85.symm bfs85 scores85 margin85

private theorem key85 : MostafaFinal.ScoresOn 3 [[18, 290, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code85 [18, 290, 290, 547] (Eq.refl [18, 290, 290, 547]) (by decide) (by decide +kernel) checked85


private def code86 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 2, 4].get⟩
private def adj86 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 7, 8, 11], [2, 3], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [4, 10]]
private def witness86 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled86 : Vector Nat 12 := #v[0, 20, 61, 36, 63, 48, 5, 5, 16, 2, 2, 16]
private theorem bfs86 : bfsCheck 12 (adjData adj86) (witnessData witness86) = true := Eq.refl true
private theorem scores86 : scoresCheck 12 2 (witnessData witness86) scaled86.toList = true := Eq.refl true
private theorem margin86 : marginCheck 12 (adjData adj86) scaled86.toList = true := Eq.refl true
private def vertices86 : Vector code86.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code86.extra 3))⟩]
private def edges86 : List (code86.Vertex × code86.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code86.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code86.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code86.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code86.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code86.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code86.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inl 2)]
private theorem increasing86 : MostafaCompact.increasing (vertices86.toList.map (vertexKey code86)) = true := Eq.refl true
private theorem verticesChecked86 : (letI := codeOrder code86; vertexVector code86.Vertex) = vertices86 :=
  vertexVector_of_increasing code86 vertices86 increasing86
private theorem edgesChecked86 : ((orderedEdges code86) == edges86) = true := Eq.refl true
private theorem adjRaw86 : ((predecessorsFrom code86 vertices86 edges86).toList == adj86.toList) = true := Eq.refl true
private theorem adjChecked86 : (letI := codeOrder code86; indexedPredecessors code86.graph) = adj86 := by
  rw [← predecessorsFrom_eq, verticesChecked86, beq_iff_eq.mp edgesChecked86]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw86)
private theorem checked86 :
    4 * codeD code86 < (Fintype.card code86.Vertex - 6) * codeC code86 :=
  MostafaFinal.strict_of_compact code86 adj86 witness86 scaled86 2
    adjChecked86.symm bfs86 scores86 margin86

private theorem key86 : MostafaFinal.ScoresOn 3 [[19, 288, 290, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code86 [19, 288, 290, 548] (Eq.refl [19, 288, 290, 548]) (by decide) (by decide +kernel) checked86


private def code87 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 3, 3].get⟩
private def adj87 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 8, 9, 11], [2, 3], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [4, 10]]
private def witness87 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (4, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled87 : Vector Nat 12 := #v[0, 20, 64, 36, 59, 48, 10, 2, 8, 9, 1, 9]
private theorem bfs87 : bfsCheck 12 (adjData adj87) (witnessData witness87) = true := Eq.refl true
private theorem scores87 : scoresCheck 12 2 (witnessData witness87) scaled87.toList = true := Eq.refl true
private theorem margin87 : marginCheck 12 (adjData adj87) scaled87.toList = true := Eq.refl true
private def vertices87 : Vector code87.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code87.extra 3))⟩]
private def edges87 : List (code87.Vertex × code87.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code87.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code87.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code87.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code87.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inl 2)]
private theorem increasing87 : MostafaCompact.increasing (vertices87.toList.map (vertexKey code87)) = true := Eq.refl true
private theorem verticesChecked87 : (letI := codeOrder code87; vertexVector code87.Vertex) = vertices87 :=
  vertexVector_of_increasing code87 vertices87 increasing87
private theorem edgesChecked87 : ((orderedEdges code87) == edges87) = true := Eq.refl true
private theorem adjRaw87 : ((predecessorsFrom code87 vertices87 edges87).toList == adj87.toList) = true := Eq.refl true
private theorem adjChecked87 : (letI := codeOrder code87; indexedPredecessors code87.graph) = adj87 := by
  rw [← predecessorsFrom_eq, verticesChecked87, beq_iff_eq.mp edgesChecked87]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw87)
private theorem checked87 :
    4 * codeD code87 < (Fintype.card code87.Vertex - 6) * codeC code87 :=
  MostafaFinal.strict_of_compact code87 adj87 witness87 scaled87 2
    adjChecked87.symm bfs87 scores87 margin87

private theorem key87 : MostafaFinal.ScoresOn 3 [[19, 288, 291, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code87 [19, 288, 291, 547] (Eq.refl [19, 288, 291, 547]) (by decide) (by decide +kernel) checked87


private def code88 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 1, 1, 4].get⟩
private def adj88 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 6, 7], [1, 6], [5, 7, 8, 11], [2, 4], [2, 3], [2, 4], [4, 9], [8, 10], [9, 11], [4, 10]]
private def witness88 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (5, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (4, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (3, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled88 : Vector Nat 12 := #v[0, 20, 57, 36, 59, 25, 48, 25, 16, 2, 2, 16]
private theorem bfs88 : bfsCheck 12 (adjData adj88) (witnessData witness88) = true := Eq.refl true
private theorem scores88 : scoresCheck 12 2 (witnessData witness88) scaled88.toList = true := Eq.refl true
private theorem margin88 : marginCheck 12 (adjData adj88) scaled88.toList = true := Eq.refl true
private def vertices88 : Vector code88.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code88.extra 3))⟩]
private def edges88 : List (code88.Vertex × code88.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code88.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code88.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code88.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code88.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code88.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code88.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inl 2)]
private theorem increasing88 : MostafaCompact.increasing (vertices88.toList.map (vertexKey code88)) = true := Eq.refl true
private theorem verticesChecked88 : (letI := codeOrder code88; vertexVector code88.Vertex) = vertices88 :=
  vertexVector_of_increasing code88 vertices88 increasing88
private theorem edgesChecked88 : ((orderedEdges code88) == edges88) = true := Eq.refl true
private theorem adjRaw88 : ((predecessorsFrom code88 vertices88 edges88).toList == adj88.toList) = true := Eq.refl true
private theorem adjChecked88 : (letI := codeOrder code88; indexedPredecessors code88.graph) = adj88 := by
  rw [← predecessorsFrom_eq, verticesChecked88, beq_iff_eq.mp edgesChecked88]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw88)
private theorem checked88 :
    4 * codeD code88 < (Fintype.card code88.Vertex - 6) * codeC code88 :=
  MostafaFinal.strict_of_compact code88 adj88 witness88 scaled88 2
    adjChecked88.symm bfs88 scores88 margin88

private theorem key88 : MostafaFinal.ScoresOn 3 [[19, 289, 289, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code88 [19, 289, 289, 548] (Eq.refl [19, 289, 289, 548]) (by decide) (by decide +kernel) checked88


private def code89 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 1, 2, 3].get⟩
private def adj89 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 6, 7], [1, 6], [5, 8, 9, 11], [2, 4], [2, 3], [2, 8], [4, 7], [4, 10], [9, 11], [4, 10]]
private def witness89 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (3, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled89 : Vector Nat 12 := #v[0, 20, 58, 36, 51, 40, 48, 10, 8, 9, 1, 9]
private theorem bfs89 : bfsCheck 12 (adjData adj89) (witnessData witness89) = true := Eq.refl true
private theorem scores89 : scoresCheck 12 2 (witnessData witness89) scaled89.toList = true := Eq.refl true
private theorem margin89 : marginCheck 12 (adjData adj89) scaled89.toList = true := Eq.refl true
private def vertices89 : Vector code89.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code89.extra 3))⟩]
private def edges89 : List (code89.Vertex × code89.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code89.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code89.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code89.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code89.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inl 2)]
private theorem increasing89 : MostafaCompact.increasing (vertices89.toList.map (vertexKey code89)) = true := Eq.refl true
private theorem verticesChecked89 : (letI := codeOrder code89; vertexVector code89.Vertex) = vertices89 :=
  vertexVector_of_increasing code89 vertices89 increasing89
private theorem edgesChecked89 : ((orderedEdges code89) == edges89) = true := Eq.refl true
private theorem adjRaw89 : ((predecessorsFrom code89 vertices89 edges89).toList == adj89.toList) = true := Eq.refl true
private theorem adjChecked89 : (letI := codeOrder code89; indexedPredecessors code89.graph) = adj89 := by
  rw [← predecessorsFrom_eq, verticesChecked89, beq_iff_eq.mp edgesChecked89]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw89)
private theorem checked89 :
    4 * codeD code89 < (Fintype.card code89.Vertex - 6) * codeC code89 :=
  MostafaFinal.strict_of_compact code89 adj89 witness89 scaled89 2
    adjChecked89.symm bfs89 scores89 margin89

private theorem key89 : MostafaFinal.ScoresOn 3 [[19, 289, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code89 [19, 289, 290, 547] (Eq.refl [19, 289, 290, 547]) (by decide) (by decide +kernel) checked89

def keys : List (List ℕ) := [[17, 289, 290, 549],
  [17, 289, 291, 548],
  [17, 289, 292, 547],
  [17, 290, 290, 548],
  [17, 290, 291, 547],
  [18, 288, 290, 549],
  [18, 288, 291, 548],
  [18, 288, 292, 547],
  [18, 289, 289, 549],
  [18, 289, 290, 548],
  [18, 289, 291, 547],
  [18, 290, 290, 547],
  [19, 288, 290, 548],
  [19, 288, 291, 547],
  [19, 289, 289, 548],
  [19, 289, 290, 547]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key74, MostafaFinal.scoresOn_append.mpr
        ⟨key75, MostafaFinal.scoresOn_append.mpr
          ⟨key76, MostafaFinal.scoresOn_append.mpr
            ⟨key77, MostafaFinal.scoresOn_append.mpr
              ⟨key78, MostafaFinal.scoresOn_append.mpr
                ⟨key79, MostafaFinal.scoresOn_append.mpr
                  ⟨key80, MostafaFinal.scoresOn_append.mpr
                    ⟨key81, MostafaFinal.scoresOn_append.mpr
                      ⟨key82, MostafaFinal.scoresOn_append.mpr
                        ⟨key83, MostafaFinal.scoresOn_append.mpr
                          ⟨key84, MostafaFinal.scoresOn_append.mpr
                            ⟨key85, MostafaFinal.scoresOn_append.mpr
                              ⟨key86, MostafaFinal.scoresOn_append.mpr
                                ⟨key87, MostafaFinal.scoresOn_append.mpr
                                  ⟨key88, key89⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At74N16
