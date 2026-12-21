/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At346N16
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
namespace Orbit3At346N16

private def code346 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 2, 3, 3].get⟩
private def adj346 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 10], [1, 4], [3, 6, 9, 12], [2, 6], [4, 5], [2, 8], [7, 9], [4, 8], [2, 11], [10, 12], [4, 11]]
private def witness346 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled346 : Vector Nat 13 := #v[0, 22, 21, 40, 75, 14, 20, 10, 14, 22, 10, 14, 22]
private theorem bfs346 : bfsCheck 13 (adjData adj346) (witnessData witness346) = true := Eq.refl true
private theorem scores346 : scoresCheck 13 2 (witnessData witness346) scaled346.toList = true := Eq.refl true
private theorem margin346 : marginCheck 13 (adjData adj346) scaled346.toList = true := Eq.refl true
private def vertices346 : Vector code346.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code346.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code346.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code346.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code346.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code346.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code346.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code346.extra 3))⟩]
private def edges346 : List (code346.Vertex × code346.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code346.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code346.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code346.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code346.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code346.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code346.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code346.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code346.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code346.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code346.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code346.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code346.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code346.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code346.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code346.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code346.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code346.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code346.extra 3))⟩, Sum.inl 2)]
private theorem increasing346 : MostafaCompact.increasing (vertices346.toList.map (vertexKey code346)) = true := Eq.refl true
private theorem verticesChecked346 : (letI := codeOrder code346; vertexVector code346.Vertex) = vertices346 :=
  vertexVector_of_increasing code346 vertices346 increasing346
private theorem edgesChecked346 : ((orderedEdges code346) == edges346) = true := Eq.refl true
private theorem adjRaw346 : ((predecessorsFrom code346 vertices346 edges346).toList == adj346.toList) = true := Eq.refl true
private theorem adjChecked346 : (letI := codeOrder code346; indexedPredecessors code346.graph) = adj346 := by
  rw [← predecessorsFrom_eq, verticesChecked346, beq_iff_eq.mp edgesChecked346]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw346)
private theorem checked346 :
    4 * codeD code346 < (Fintype.card code346.Vertex - 6) * codeC code346 :=
  MostafaFinal.strict_of_compact code346 adj346 witness346 scaled346 2
    adjChecked346.symm bfs346 scores346 margin346

private theorem key346 : MostafaFinal.ScoresOn 3 [[34, 290, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code346 [34, 290, 291, 291] (Eq.refl [34, 290, 291, 291]) (by decide) (by decide +kernel) checked346


private def code347 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 2, 5].get⟩
private def adj347 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 5, 7, 12], [3, 4], [2, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness347 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled347 : Vector Nat 13 := #v[0, 22, 39, 40, 83, 54, 3, 7, 20, 8, 6, 16, 28]
private theorem bfs347 : bfsCheck 13 (adjData adj347) (witnessData witness347) = true := Eq.refl true
private theorem scores347 : scoresCheck 13 2 (witnessData witness347) scaled347.toList = true := Eq.refl true
private theorem margin347 : marginCheck 13 (adjData adj347) scaled347.toList = true := Eq.refl true
private def vertices347 : Vector code347.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code347.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code347.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code347.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code347.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code347.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code347.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code347.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code347.extra 3))⟩]
private def edges347 : List (code347.Vertex × code347.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code347.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code347.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code347.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code347.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code347.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code347.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code347.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code347.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code347.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code347.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code347.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code347.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code347.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code347.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code347.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code347.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code347.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code347.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code347.extra 3))⟩, Sum.inl 2)]
private theorem increasing347 : MostafaCompact.increasing (vertices347.toList.map (vertexKey code347)) = true := Eq.refl true
private theorem verticesChecked347 : (letI := codeOrder code347; vertexVector code347.Vertex) = vertices347 :=
  vertexVector_of_increasing code347 vertices347 increasing347
private theorem edgesChecked347 : ((orderedEdges code347) == edges347) = true := Eq.refl true
private theorem adjRaw347 : ((predecessorsFrom code347 vertices347 edges347).toList == adj347.toList) = true := Eq.refl true
private theorem adjChecked347 : (letI := codeOrder code347; indexedPredecessors code347.graph) = adj347 := by
  rw [← predecessorsFrom_eq, verticesChecked347, beq_iff_eq.mp edgesChecked347]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw347)
private theorem checked347 :
    4 * codeD code347 < (Fintype.card code347.Vertex - 6) * codeC code347 :=
  MostafaFinal.strict_of_compact code347 adj347 witness347 scaled347 2
    adjChecked347.symm bfs347 scores347 margin347

private theorem key347 : MostafaFinal.ScoresOn 3 [[35, 288, 290, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code347 [35, 288, 290, 293] (Eq.refl [35, 288, 290, 293]) (by decide) (by decide +kernel) checked347


private def code348 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 3, 4].get⟩
private def adj348 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 9], [1, 5], [2, 5, 8, 12], [3, 4], [2, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [4, 11]]
private def witness348 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (2, 1), (5, 2), (3, 2), (4, 2), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 2), (4, 1), (2, 1), (3, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled348 : Vector Nat 13 := #v[0, 22, 41, 40, 85, 54, 6, 2, 14, 14, 5, 9, 22]
private theorem bfs348 : bfsCheck 13 (adjData adj348) (witnessData witness348) = true := Eq.refl true
private theorem scores348 : scoresCheck 13 2 (witnessData witness348) scaled348.toList = true := Eq.refl true
private theorem margin348 : marginCheck 13 (adjData adj348) scaled348.toList = true := Eq.refl true
private def vertices348 : Vector code348.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code348.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code348.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code348.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code348.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code348.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code348.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code348.extra 3))⟩]
private def edges348 : List (code348.Vertex × code348.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code348.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code348.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code348.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code348.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code348.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code348.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code348.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code348.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code348.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code348.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code348.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code348.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code348.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code348.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code348.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code348.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code348.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code348.extra 3))⟩, Sum.inl 2)]
private theorem increasing348 : MostafaCompact.increasing (vertices348.toList.map (vertexKey code348)) = true := Eq.refl true
private theorem verticesChecked348 : (letI := codeOrder code348; vertexVector code348.Vertex) = vertices348 :=
  vertexVector_of_increasing code348 vertices348 increasing348
private theorem edgesChecked348 : ((orderedEdges code348) == edges348) = true := Eq.refl true
private theorem adjRaw348 : ((predecessorsFrom code348 vertices348 edges348).toList == adj348.toList) = true := Eq.refl true
private theorem adjChecked348 : (letI := codeOrder code348; indexedPredecessors code348.graph) = adj348 := by
  rw [← predecessorsFrom_eq, verticesChecked348, beq_iff_eq.mp edgesChecked348]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw348)
private theorem checked348 :
    4 * codeD code348 < (Fintype.card code348.Vertex - 6) * codeC code348 :=
  MostafaFinal.strict_of_compact code348 adj348 witness348 scaled348 2
    adjChecked348.symm bfs348 scores348 margin348

private theorem key348 : MostafaFinal.ScoresOn 3 [[35, 288, 291, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code348 [35, 288, 291, 292] (Eq.refl [35, 288, 291, 292]) (by decide) (by decide +kernel) checked348


private def code349 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 1, 1, 5].get⟩
private def adj349 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 6], [5, 6, 7, 12], [2, 4], [3, 4], [2, 4], [2, 9], [8, 10], [9, 11], [10, 12], [4, 11]]
private def witness349 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (4, 1), (5, 1), (3, 1), (5, 1), (7, 2), (8, 3), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (3, 2), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(8, 3), (7, 3), (2, 1), (6, 3), (4, 3), (3, 1), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 3), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled349 : Vector Nat 13 := #v[0, 66, 87, 120, 239, 47, 162, 47, 52, 28, 32, 60, 92]
private theorem bfs349 : bfsCheck 13 (adjData adj349) (witnessData witness349) = true := Eq.refl true
private theorem scores349 : scoresCheck 13 6 (witnessData witness349) scaled349.toList = true := Eq.refl true
private theorem margin349 : marginCheck 13 (adjData adj349) scaled349.toList = true := Eq.refl true
private def vertices349 : Vector code349.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code349.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code349.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code349.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code349.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code349.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code349.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code349.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code349.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code349.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code349.extra 3))⟩]
private def edges349 : List (code349.Vertex × code349.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code349.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code349.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code349.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code349.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code349.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code349.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code349.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code349.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code349.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code349.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code349.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code349.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code349.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code349.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code349.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code349.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code349.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code349.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code349.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code349.extra 3))⟩, Sum.inl 2)]
private theorem increasing349 : MostafaCompact.increasing (vertices349.toList.map (vertexKey code349)) = true := Eq.refl true
private theorem verticesChecked349 : (letI := codeOrder code349; vertexVector code349.Vertex) = vertices349 :=
  vertexVector_of_increasing code349 vertices349 increasing349
private theorem edgesChecked349 : ((orderedEdges code349) == edges349) = true := Eq.refl true
private theorem adjRaw349 : ((predecessorsFrom code349 vertices349 edges349).toList == adj349.toList) = true := Eq.refl true
private theorem adjChecked349 : (letI := codeOrder code349; indexedPredecessors code349.graph) = adj349 := by
  rw [← predecessorsFrom_eq, verticesChecked349, beq_iff_eq.mp edgesChecked349]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw349)
private theorem checked349 :
    4 * codeD code349 < (Fintype.card code349.Vertex - 6) * codeC code349 :=
  MostafaFinal.strict_of_compact code349 adj349 witness349 scaled349 6
    adjChecked349.symm bfs349 scores349 margin349

private theorem key349 : MostafaFinal.ScoresOn 3 [[35, 289, 289, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code349 [35, 289, 289, 293] (Eq.refl [35, 289, 289, 293]) (by decide) (by decide +kernel) checked349


private def code350 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 1, 2, 4].get⟩
private def adj350 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 6, 8, 12], [2, 4], [3, 4], [2, 8], [4, 7], [2, 10], [9, 11], [10, 12], [4, 11]]
private def witness350 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled350 : Vector Nat 13 := #v[0, 22, 24, 40, 80, 22, 54, 5, 13, 10, 7, 15, 26]
private theorem bfs350 : bfsCheck 13 (adjData adj350) (witnessData witness350) = true := Eq.refl true
private theorem scores350 : scoresCheck 13 2 (witnessData witness350) scaled350.toList = true := Eq.refl true
private theorem margin350 : marginCheck 13 (adjData adj350) scaled350.toList = true := Eq.refl true
private def vertices350 : Vector code350.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code350.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code350.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code350.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code350.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code350.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code350.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code350.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code350.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code350.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code350.extra 3))⟩]
private def edges350 : List (code350.Vertex × code350.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code350.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code350.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code350.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code350.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code350.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code350.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code350.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code350.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code350.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code350.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code350.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code350.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code350.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code350.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code350.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code350.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code350.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code350.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code350.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code350.extra 3))⟩, Sum.inl 2)]
private theorem increasing350 : MostafaCompact.increasing (vertices350.toList.map (vertexKey code350)) = true := Eq.refl true
private theorem verticesChecked350 : (letI := codeOrder code350; vertexVector code350.Vertex) = vertices350 :=
  vertexVector_of_increasing code350 vertices350 increasing350
private theorem edgesChecked350 : ((orderedEdges code350) == edges350) = true := Eq.refl true
private theorem adjRaw350 : ((predecessorsFrom code350 vertices350 edges350).toList == adj350.toList) = true := Eq.refl true
private theorem adjChecked350 : (letI := codeOrder code350; indexedPredecessors code350.graph) = adj350 := by
  rw [← predecessorsFrom_eq, verticesChecked350, beq_iff_eq.mp edgesChecked350]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw350)
private theorem checked350 :
    4 * codeD code350 < (Fintype.card code350.Vertex - 6) * codeC code350 :=
  MostafaFinal.strict_of_compact code350 adj350 witness350 scaled350 2
    adjChecked350.symm bfs350 scores350 margin350

private theorem key350 : MostafaFinal.ScoresOn 3 [[35, 289, 290, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code350 [35, 289, 290, 292] (Eq.refl [35, 289, 290, 292]) (by decide) (by decide +kernel) checked350


private def code351 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 1, 3, 3].get⟩
private def adj351 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 10], [1, 6], [5, 6, 9, 12], [2, 4], [3, 4], [2, 8], [7, 9], [4, 8], [2, 11], [10, 12], [4, 11]]
private def witness351 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (4, 1), (5, 1), (3, 1), (7, 2), (6, 1), (5, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (3, 2), (2, 1), (4, 2), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled351 : Vector Nat 13 := #v[0, 66, 77, 120, 245, 70, 162, 23, 28, 59, 23, 28, 59]
private theorem bfs351 : bfsCheck 13 (adjData adj351) (witnessData witness351) = true := Eq.refl true
private theorem scores351 : scoresCheck 13 6 (witnessData witness351) scaled351.toList = true := Eq.refl true
private theorem margin351 : marginCheck 13 (adjData adj351) scaled351.toList = true := Eq.refl true
private def vertices351 : Vector code351.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code351.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code351.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code351.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code351.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code351.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code351.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code351.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code351.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code351.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code351.extra 3))⟩]
private def edges351 : List (code351.Vertex × code351.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code351.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code351.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code351.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code351.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code351.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code351.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code351.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code351.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code351.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code351.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code351.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code351.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code351.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code351.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code351.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code351.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code351.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code351.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code351.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code351.extra 3))⟩, Sum.inl 2)]
private theorem increasing351 : MostafaCompact.increasing (vertices351.toList.map (vertexKey code351)) = true := Eq.refl true
private theorem verticesChecked351 : (letI := codeOrder code351; vertexVector code351.Vertex) = vertices351 :=
  vertexVector_of_increasing code351 vertices351 increasing351
private theorem edgesChecked351 : ((orderedEdges code351) == edges351) = true := Eq.refl true
private theorem adjRaw351 : ((predecessorsFrom code351 vertices351 edges351).toList == adj351.toList) = true := Eq.refl true
private theorem adjChecked351 : (letI := codeOrder code351; indexedPredecessors code351.graph) = adj351 := by
  rw [← predecessorsFrom_eq, verticesChecked351, beq_iff_eq.mp edgesChecked351]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw351)
private theorem checked351 :
    4 * codeD code351 < (Fintype.card code351.Vertex - 6) * codeC code351 :=
  MostafaFinal.strict_of_compact code351 adj351 witness351 scaled351 6
    adjChecked351.symm bfs351 scores351 margin351

private theorem key351 : MostafaFinal.ScoresOn 3 [[35, 289, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code351 [35, 289, 291, 291] (Eq.refl [35, 289, 291, 291]) (by decide) (by decide +kernel) checked351


private def code352 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 2, 2, 3].get⟩
private def adj352 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [6, 7, 9, 12], [2, 6], [4, 5], [3, 4], [2, 9], [4, 8], [2, 11], [10, 12], [4, 11]]
private def witness352 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (7, 2), (2, 1), (4, 1), (6, 1), (5, 1), (3, 1), (6, 1), (5, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (6, 2), (1, 1), (3, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (0, 1), (5, 2), (3, 2), (1, 1), (2, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 2), (0, 1), (2, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled352 : Vector Nat 13 := #v[0, 22, 16, 40, 80, 10, 18, 54, 10, 18, 8, 14, 24]
private theorem bfs352 : bfsCheck 13 (adjData adj352) (witnessData witness352) = true := Eq.refl true
private theorem scores352 : scoresCheck 13 2 (witnessData witness352) scaled352.toList = true := Eq.refl true
private theorem margin352 : marginCheck 13 (adjData adj352) scaled352.toList = true := Eq.refl true
private def vertices352 : Vector code352.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code352.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code352.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code352.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code352.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code352.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code352.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code352.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code352.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code352.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code352.extra 3))⟩]
private def edges352 : List (code352.Vertex × code352.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code352.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code352.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code352.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code352.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code352.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code352.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code352.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code352.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code352.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code352.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code352.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code352.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code352.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code352.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code352.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code352.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code352.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code352.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code352.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code352.extra 3))⟩, Sum.inl 2)]
private theorem increasing352 : MostafaCompact.increasing (vertices352.toList.map (vertexKey code352)) = true := Eq.refl true
private theorem verticesChecked352 : (letI := codeOrder code352; vertexVector code352.Vertex) = vertices352 :=
  vertexVector_of_increasing code352 vertices352 increasing352
private theorem edgesChecked352 : ((orderedEdges code352) == edges352) = true := Eq.refl true
private theorem adjRaw352 : ((predecessorsFrom code352 vertices352 edges352).toList == adj352.toList) = true := Eq.refl true
private theorem adjChecked352 : (letI := codeOrder code352; indexedPredecessors code352.graph) = adj352 := by
  rw [← predecessorsFrom_eq, verticesChecked352, beq_iff_eq.mp edgesChecked352]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw352)
private theorem checked352 :
    4 * codeD code352 < (Fintype.card code352.Vertex - 6) * codeC code352 :=
  MostafaFinal.strict_of_compact code352 adj352 witness352 scaled352 2
    adjChecked352.symm bfs352 scores352 margin352

private theorem key352 : MostafaFinal.ScoresOn 3 [[35, 290, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code352 [35, 290, 290, 291] (Eq.refl [35, 290, 290, 291]) (by decide) (by decide +kernel) checked352


private def code353 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 0, 2, 4].get⟩
private def adj353 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 9], [1, 5], [2, 7, 8, 12], [3, 8], [2, 7], [4, 6], [4, 5], [2, 10], [9, 11], [10, 12], [4, 11]]
private def witness353 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(6, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (2, 1), (6, 2), (3, 2), (5, 2), (3, 1), (4, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 2), (5, 1), (2, 1), (4, 1), (4, 3), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled353 : Vector Nat 13 := #v[0, 66, 104, 120, 254, 162, 8, 23, 192, 39, 14, 29, 69]
private theorem bfs353 : bfsCheck 13 (adjData adj353) (witnessData witness353) = true := Eq.refl true
private theorem scores353 : scoresCheck 13 6 (witnessData witness353) scaled353.toList = true := Eq.refl true
private theorem margin353 : marginCheck 13 (adjData adj353) scaled353.toList = true := Eq.refl true
private def vertices353 : Vector code353.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code353.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code353.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code353.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code353.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code353.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code353.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code353.extra 3))⟩]
private def edges353 : List (code353.Vertex × code353.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code353.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code353.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code353.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code353.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code353.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code353.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code353.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code353.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code353.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code353.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code353.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code353.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code353.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code353.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code353.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code353.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inl 2)]
private theorem increasing353 : MostafaCompact.increasing (vertices353.toList.map (vertexKey code353)) = true := Eq.refl true
private theorem verticesChecked353 : (letI := codeOrder code353; vertexVector code353.Vertex) = vertices353 :=
  vertexVector_of_increasing code353 vertices353 increasing353
private theorem edgesChecked353 : ((orderedEdges code353) == edges353) = true := Eq.refl true
private theorem adjRaw353 : ((predecessorsFrom code353 vertices353 edges353).toList == adj353.toList) = true := Eq.refl true
private theorem adjChecked353 : (letI := codeOrder code353; indexedPredecessors code353.graph) = adj353 := by
  rw [← predecessorsFrom_eq, verticesChecked353, beq_iff_eq.mp edgesChecked353]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw353)
private theorem checked353 :
    4 * codeD code353 < (Fintype.card code353.Vertex - 6) * codeC code353 :=
  MostafaFinal.strict_of_compact code353 adj353 witness353 scaled353 6
    adjChecked353.symm bfs353 scores353 margin353

private theorem key353 : MostafaFinal.ScoresOn 3 [[36, 288, 290, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code353 [36, 288, 290, 292] (Eq.refl [36, 288, 290, 292]) (by decide) (by decide +kernel) checked353


private def code354 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 0, 3, 3].get⟩
private def adj354 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 10], [1, 5], [2, 8, 9, 12], [3, 9], [2, 7], [6, 8], [4, 7], [4, 5], [2, 11], [10, 12], [4, 11]]
private def witness354 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 1), (7, 1), (6, 1), (4, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled354 : Vector Nat 13 := #v[0, 22, 35, 40, 85, 54, 5, 2, 15, 64, 5, 2, 15]
private theorem bfs354 : bfsCheck 13 (adjData adj354) (witnessData witness354) = true := Eq.refl true
private theorem scores354 : scoresCheck 13 2 (witnessData witness354) scaled354.toList = true := Eq.refl true
private theorem margin354 : marginCheck 13 (adjData adj354) scaled354.toList = true := Eq.refl true
private def vertices354 : Vector code354.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code354.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code354.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code354.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code354.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code354.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code354.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code354.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code354.extra 3))⟩]
private def edges354 : List (code354.Vertex × code354.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code354.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code354.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code354.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code354.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code354.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code354.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code354.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code354.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code354.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code354.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code354.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code354.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code354.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code354.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code354.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code354.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code354.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inl 2)]
private theorem increasing354 : MostafaCompact.increasing (vertices354.toList.map (vertexKey code354)) = true := Eq.refl true
private theorem verticesChecked354 : (letI := codeOrder code354; vertexVector code354.Vertex) = vertices354 :=
  vertexVector_of_increasing code354 vertices354 increasing354
private theorem edgesChecked354 : ((orderedEdges code354) == edges354) = true := Eq.refl true
private theorem adjRaw354 : ((predecessorsFrom code354 vertices354 edges354).toList == adj354.toList) = true := Eq.refl true
private theorem adjChecked354 : (letI := codeOrder code354; indexedPredecessors code354.graph) = adj354 := by
  rw [← predecessorsFrom_eq, verticesChecked354, beq_iff_eq.mp edgesChecked354]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw354)
private theorem checked354 :
    4 * codeD code354 < (Fintype.card code354.Vertex - 6) * codeC code354 :=
  MostafaFinal.strict_of_compact code354 adj354 witness354 scaled354 2
    adjChecked354.symm bfs354 scores354 margin354

private theorem key354 : MostafaFinal.ScoresOn 3 [[36, 288, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code354 [36, 288, 291, 291] (Eq.refl [36, 288, 291, 291]) (by decide) (by decide +kernel) checked354


private def code355 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 1, 1, 4].get⟩
private def adj355 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 8, 12], [2, 4], [3, 8], [2, 4], [4, 6], [2, 10], [9, 11], [10, 12], [4, 11]]
private def witness355 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (8, 2), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (7, 2), (7, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (0, 1), (5, 2), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (1, 1), (6, 2), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (3, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 2), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled355 : Vector Nat 13 := #v[0, 22, 21, 40, 81, 13, 54, 13, 64, 8, 6, 16, 28]
private theorem bfs355 : bfsCheck 13 (adjData adj355) (witnessData witness355) = true := Eq.refl true
private theorem scores355 : scoresCheck 13 2 (witnessData witness355) scaled355.toList = true := Eq.refl true
private theorem margin355 : marginCheck 13 (adjData adj355) scaled355.toList = true := Eq.refl true
private def vertices355 : Vector code355.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code355.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code355.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code355.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code355.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code355.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code355.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code355.extra 3))⟩]
private def edges355 : List (code355.Vertex × code355.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code355.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code355.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code355.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code355.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code355.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code355.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code355.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code355.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code355.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code355.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code355.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code355.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code355.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code355.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code355.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code355.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inl 2)]
private theorem increasing355 : MostafaCompact.increasing (vertices355.toList.map (vertexKey code355)) = true := Eq.refl true
private theorem verticesChecked355 : (letI := codeOrder code355; vertexVector code355.Vertex) = vertices355 :=
  vertexVector_of_increasing code355 vertices355 increasing355
private theorem edgesChecked355 : ((orderedEdges code355) == edges355) = true := Eq.refl true
private theorem adjRaw355 : ((predecessorsFrom code355 vertices355 edges355).toList == adj355.toList) = true := Eq.refl true
private theorem adjChecked355 : (letI := codeOrder code355; indexedPredecessors code355.graph) = adj355 := by
  rw [← predecessorsFrom_eq, verticesChecked355, beq_iff_eq.mp edgesChecked355]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw355)
private theorem checked355 :
    4 * codeD code355 < (Fintype.card code355.Vertex - 6) * codeC code355 :=
  MostafaFinal.strict_of_compact code355 adj355 witness355 scaled355 2
    adjChecked355.symm bfs355 scores355 margin355

private theorem key355 : MostafaFinal.ScoresOn 3 [[36, 289, 289, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code355 [36, 289, 289, 292] (Eq.refl [36, 289, 289, 292]) (by decide) (by decide +kernel) checked355


private def code356 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 1, 2, 3].get⟩
private def adj356 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 10], [1, 6], [5, 8, 9, 12], [2, 4], [3, 9], [2, 8], [4, 7], [4, 6], [2, 11], [10, 12], [4, 11]]
private def witness356 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (1, 1), (6, 2), (3, 2), (2, 1), (5, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 2), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled356 : Vector Nat 13 := #v[0, 22, 17, 40, 82, 19, 54, 4, 14, 64, 6, 9, 21]
private theorem bfs356 : bfsCheck 13 (adjData adj356) (witnessData witness356) = true := Eq.refl true
private theorem scores356 : scoresCheck 13 2 (witnessData witness356) scaled356.toList = true := Eq.refl true
private theorem margin356 : marginCheck 13 (adjData adj356) scaled356.toList = true := Eq.refl true
private def vertices356 : Vector code356.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code356.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code356.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code356.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code356.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code356.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code356.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code356.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code356.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code356.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code356.extra 3))⟩]
private def edges356 : List (code356.Vertex × code356.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code356.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code356.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code356.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code356.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code356.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code356.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code356.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code356.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code356.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code356.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code356.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code356.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code356.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code356.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code356.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code356.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code356.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code356.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code356.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code356.extra 3))⟩, Sum.inl 2)]
private theorem increasing356 : MostafaCompact.increasing (vertices356.toList.map (vertexKey code356)) = true := Eq.refl true
private theorem verticesChecked356 : (letI := codeOrder code356; vertexVector code356.Vertex) = vertices356 :=
  vertexVector_of_increasing code356 vertices356 increasing356
private theorem edgesChecked356 : ((orderedEdges code356) == edges356) = true := Eq.refl true
private theorem adjRaw356 : ((predecessorsFrom code356 vertices356 edges356).toList == adj356.toList) = true := Eq.refl true
private theorem adjChecked356 : (letI := codeOrder code356; indexedPredecessors code356.graph) = adj356 := by
  rw [← predecessorsFrom_eq, verticesChecked356, beq_iff_eq.mp edgesChecked356]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw356)
private theorem checked356 :
    4 * codeD code356 < (Fintype.card code356.Vertex - 6) * codeC code356 :=
  MostafaFinal.strict_of_compact code356 adj356 witness356 scaled356 2
    adjChecked356.symm bfs356 scores356 margin356

private theorem key356 : MostafaFinal.ScoresOn 3 [[36, 289, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code356 [36, 289, 290, 291] (Eq.refl [36, 289, 290, 291]) (by decide) (by decide +kernel) checked356


private def code357 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 2, 2, 2].get⟩
private def adj357 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [6, 9, 10, 12], [2, 6], [4, 5], [3, 10], [2, 9], [4, 8], [4, 7], [2, 12], [4, 11]]
private def witness357 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (8, 3), (2, 1), (5, 1), (7, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (7, 3), (1, 1), (4, 1), (6, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (6, 1), (5, 1)], #v[(8, 3), (7, 3), (0, 1), (6, 3), (3, 3), (1, 1), (2, 1), (5, 3), (1, 1), (2, 1), (4, 3), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (6, 3), (0, 1), (3, 1), (5, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 3), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (5, 3), (1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (3, 2), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (3, 2), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (2, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled357 : Vector Nat 13 := #v[0, 66, 36, 120, 246, 24, 54, 162, 24, 54, 192, 24, 54]
private theorem bfs357 : bfsCheck 13 (adjData adj357) (witnessData witness357) = true := Eq.refl true
private theorem scores357 : scoresCheck 13 6 (witnessData witness357) scaled357.toList = true := Eq.refl true
private theorem margin357 : marginCheck 13 (adjData adj357) scaled357.toList = true := Eq.refl true
private def vertices357 : Vector code357.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code357.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code357.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code357.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code357.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code357.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code357.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code357.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code357.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code357.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code357.extra 3))⟩]
private def edges357 : List (code357.Vertex × code357.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code357.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code357.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code357.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code357.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code357.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code357.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code357.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code357.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code357.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code357.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code357.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code357.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code357.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code357.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code357.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code357.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code357.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code357.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code357.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code357.extra 3))⟩, Sum.inl 2)]
private theorem increasing357 : MostafaCompact.increasing (vertices357.toList.map (vertexKey code357)) = true := Eq.refl true
private theorem verticesChecked357 : (letI := codeOrder code357; vertexVector code357.Vertex) = vertices357 :=
  vertexVector_of_increasing code357 vertices357 increasing357
private theorem edgesChecked357 : ((orderedEdges code357) == edges357) = true := Eq.refl true
private theorem adjRaw357 : ((predecessorsFrom code357 vertices357 edges357).toList == adj357.toList) = true := Eq.refl true
private theorem adjChecked357 : (letI := codeOrder code357; indexedPredecessors code357.graph) = adj357 := by
  rw [← predecessorsFrom_eq, verticesChecked357, beq_iff_eq.mp edgesChecked357]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw357)
private theorem checked357 :
    4 * codeD code357 < (Fintype.card code357.Vertex - 6) * codeC code357 :=
  MostafaFinal.strict_of_compact code357 adj357 witness357 scaled357 6
    adjChecked357.symm bfs357 scores357 margin357

private theorem key357 : MostafaFinal.ScoresOn 3 [[36, 290, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code357 [36, 290, 290, 290] (Eq.refl [36, 290, 290, 290]) (by decide) (by decide +kernel) checked357


private def code358 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[5, 0, 2, 3].get⟩
private def adj358 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 9], [1, 5], [2, 7, 11, 12], [3, 8], [2, 7], [4, 6], [5, 12], [2, 10], [9, 11], [4, 10], [4, 8]]
private def witness358 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (6, 1), (3, 1), (8, 2), (7, 1), (4, 1), (8, 1), (8, 1), (7, 1), (5, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (5, 1), (2, 1), (7, 2), (6, 1), (3, 1), (7, 1), (7, 1), (6, 1), (4, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (1, 1), (6, 2), (5, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1)], #v[(8, 2), (7, 2), (1, 1), (6, 2), (2, 2), (5, 2), (0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 2), (3, 2)], #v[(7, 1), (6, 1), (2, 2), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]
private def scaled358 : Vector Nat 13 := #v[0, 22, 28, 40, 82, 54, 2, 8, 64, 4, 2, 16, 70]
private theorem bfs358 : bfsCheck 13 (adjData adj358) (witnessData witness358) = true := Eq.refl true
private theorem scores358 : scoresCheck 13 2 (witnessData witness358) scaled358.toList = true := Eq.refl true
private theorem margin358 : marginCheck 13 (adjData adj358) scaled358.toList = true := Eq.refl true
private def vertices358 : Vector code358.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code358.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code358.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code358.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code358.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code358.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code358.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code358.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code358.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code358.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code358.extra 0))⟩]
private def edges358 : List (code358.Vertex × code358.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code358.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code358.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code358.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code358.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code358.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code358.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code358.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code358.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code358.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code358.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code358.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code358.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code358.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code358.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code358.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code358.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code358.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code358.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code358.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code358.extra 3))⟩, Sum.inl 2)]
private theorem increasing358 : MostafaCompact.increasing (vertices358.toList.map (vertexKey code358)) = true := Eq.refl true
private theorem verticesChecked358 : (letI := codeOrder code358; vertexVector code358.Vertex) = vertices358 :=
  vertexVector_of_increasing code358 vertices358 increasing358
private theorem edgesChecked358 : ((orderedEdges code358) == edges358) = true := Eq.refl true
private theorem adjRaw358 : ((predecessorsFrom code358 vertices358 edges358).toList == adj358.toList) = true := Eq.refl true
private theorem adjChecked358 : (letI := codeOrder code358; indexedPredecessors code358.graph) = adj358 := by
  rw [← predecessorsFrom_eq, verticesChecked358, beq_iff_eq.mp edgesChecked358]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw358)
private theorem checked358 :
    4 * codeD code358 < (Fintype.card code358.Vertex - 6) * codeC code358 :=
  MostafaFinal.strict_of_compact code358 adj358 witness358 scaled358 2
    adjChecked358.symm bfs358 scores358 margin358

private theorem key358 : MostafaFinal.ScoresOn 3 [[37, 288, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code358 [37, 288, 290, 291] (Eq.refl [37, 288, 290, 291]) (by decide) (by decide +kernel) checked358


private def code359 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[5, 1, 1, 3].get⟩
private def adj359 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 11, 12], [2, 4], [3, 8], [2, 4], [6, 12], [2, 10], [9, 11], [4, 10], [4, 8]]
private def witness359 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (8, 2), (2, 1), (6, 1), (7, 1), (3, 1), (7, 1), (4, 1), (9, 3), (8, 1), (7, 1), (5, 1)], #v[(1, 1), (0, 1), (7, 2), (1, 1), (5, 1), (6, 1), (2, 1), (6, 1), (3, 1), (8, 3), (7, 1), (6, 1), (4, 1)], #v[(8, 2), (7, 2), (0, 1), (6, 2), (2, 2), (1, 1), (5, 2), (1, 1), (4, 2), (1, 1), (2, 1), (3, 3), (3, 2)], #v[(2, 1), (1, 1), (6, 2), (0, 1), (4, 1), (5, 1), (1, 1), (5, 1), (2, 1), (7, 3), (6, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 2), (4, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 3), (2, 1), (1, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 2), (1, 1), (3, 1), (4, 1), (0, 1), (4, 1), (1, 1), (6, 3), (5, 1), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (5, 3), (4, 1), (3, 1), (1, 1)], #v[(9, 3), (8, 3), (1, 1), (7, 3), (3, 3), (2, 1), (6, 3), (2, 1), (5, 3), (0, 1), (1, 1), (2, 1), (4, 3)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (3, 2), (5, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 3), (5, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (0, 1)]]
private def scaled359 : Vector Nat 13 := #v[0, 66, 49, 120, 241, 37, 162, 37, 192, 14, 22, 62, 210]
private theorem bfs359 : bfsCheck 13 (adjData adj359) (witnessData witness359) = true := Eq.refl true
private theorem scores359 : scoresCheck 13 6 (witnessData witness359) scaled359.toList = true := Eq.refl true
private theorem margin359 : marginCheck 13 (adjData adj359) scaled359.toList = true := Eq.refl true
private def vertices359 : Vector code359.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code359.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code359.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code359.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code359.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code359.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code359.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code359.extra 0))⟩]
private def edges359 : List (code359.Vertex × code359.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code359.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code359.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code359.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code359.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code359.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code359.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code359.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code359.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code359.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code359.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code359.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code359.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code359.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code359.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code359.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code359.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code359.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inl 2)]
private theorem increasing359 : MostafaCompact.increasing (vertices359.toList.map (vertexKey code359)) = true := Eq.refl true
private theorem verticesChecked359 : (letI := codeOrder code359; vertexVector code359.Vertex) = vertices359 :=
  vertexVector_of_increasing code359 vertices359 increasing359
private theorem edgesChecked359 : ((orderedEdges code359) == edges359) = true := Eq.refl true
private theorem adjRaw359 : ((predecessorsFrom code359 vertices359 edges359).toList == adj359.toList) = true := Eq.refl true
private theorem adjChecked359 : (letI := codeOrder code359; indexedPredecessors code359.graph) = adj359 := by
  rw [← predecessorsFrom_eq, verticesChecked359, beq_iff_eq.mp edgesChecked359]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw359)
private theorem checked359 :
    4 * codeD code359 < (Fintype.card code359.Vertex - 6) * codeC code359 :=
  MostafaFinal.strict_of_compact code359 adj359 witness359 scaled359 6
    adjChecked359.symm bfs359 scores359 margin359

private theorem key359 : MostafaFinal.ScoresOn 3 [[37, 289, 289, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code359 [37, 289, 289, 291] (Eq.refl [37, 289, 289, 291]) (by decide) (by decide +kernel) checked359


private def code360 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[5, 1, 2, 2].get⟩
private def adj360 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 10], [1, 6], [5, 8, 11, 12], [2, 4], [3, 9], [2, 8], [4, 7], [6, 12], [2, 11], [4, 10], [4, 9]]
private def witness360 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (6, 1), (7, 1), (3, 1), (8, 1), (7, 1), (4, 1), (8, 1), (7, 1), (5, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (2, 1), (3, 2), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]
private def scaled360 : Vector Nat 13 := #v[0, 22, 8, 40, 80, 14, 54, 3, 15, 64, 3, 15, 70]
private theorem bfs360 : bfsCheck 13 (adjData adj360) (witnessData witness360) = true := Eq.refl true
private theorem scores360 : scoresCheck 13 2 (witnessData witness360) scaled360.toList = true := Eq.refl true
private theorem margin360 : marginCheck 13 (adjData adj360) scaled360.toList = true := Eq.refl true
private def vertices360 : Vector code360.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code360.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code360.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code360.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code360.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code360.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code360.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code360.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code360.extra 0))⟩]
private def edges360 : List (code360.Vertex × code360.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code360.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code360.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code360.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code360.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code360.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code360.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code360.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code360.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code360.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code360.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code360.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code360.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code360.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code360.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code360.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code360.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code360.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code360.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code360.extra 3))⟩, Sum.inl 2)]
private theorem increasing360 : MostafaCompact.increasing (vertices360.toList.map (vertexKey code360)) = true := Eq.refl true
private theorem verticesChecked360 : (letI := codeOrder code360; vertexVector code360.Vertex) = vertices360 :=
  vertexVector_of_increasing code360 vertices360 increasing360
private theorem edgesChecked360 : ((orderedEdges code360) == edges360) = true := Eq.refl true
private theorem adjRaw360 : ((predecessorsFrom code360 vertices360 edges360).toList == adj360.toList) = true := Eq.refl true
private theorem adjChecked360 : (letI := codeOrder code360; indexedPredecessors code360.graph) = adj360 := by
  rw [← predecessorsFrom_eq, verticesChecked360, beq_iff_eq.mp edgesChecked360]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw360)
private theorem checked360 :
    4 * codeD code360 < (Fintype.card code360.Vertex - 6) * codeC code360 :=
  MostafaFinal.strict_of_compact code360 adj360 witness360 scaled360 2
    adjChecked360.symm bfs360 scores360 margin360

private theorem key360 : MostafaFinal.ScoresOn 3 [[37, 289, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code360 [37, 289, 290, 290] (Eq.refl [37, 289, 290, 290]) (by decide) (by decide +kernel) checked360


private def code361 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[6, 0, 2, 2].get⟩
private def adj361 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 9], [1, 5], [2, 7, 10, 12], [3, 8], [2, 7], [4, 6], [5, 11], [2, 10], [4, 9], [8, 12], [4, 11]]
private def witness361 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (7, 1), (3, 1), (9, 2), (8, 1), (4, 1), (9, 2), (8, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (6, 1), (2, 1), (8, 2), (7, 1), (3, 1), (8, 2), (7, 1), (4, 1), (5, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (4, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (5, 1), (1, 1), (7, 2), (6, 1), (2, 1), (7, 2), (6, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (4, 1), (2, 2), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (4, 1), (0, 1), (6, 2), (5, 1), (1, 1), (6, 2), (5, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (1, 1), (7, 2), (2, 2), (6, 2), (0, 1), (1, 1), (5, 2), (2, 1), (3, 3), (4, 2), (3, 2)], #v[(8, 1), (7, 1), (2, 2), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 3), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (0, 1), (5, 2), (4, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (1, 1), (7, 2), (2, 2), (6, 2), (2, 1), (3, 3), (5, 2), (0, 1), (1, 1), (4, 2), (3, 2)], #v[(8, 1), (7, 1), (2, 2), (6, 1), (1, 1), (5, 1), (3, 3), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled361 : Vector Nat 13 := #v[0, 66, 62, 120, 230, 162, 5, 26, 192, 5, 26, 210, 216]
private theorem bfs361 : bfsCheck 13 (adjData adj361) (witnessData witness361) = true := Eq.refl true
private theorem scores361 : scoresCheck 13 6 (witnessData witness361) scaled361.toList = true := Eq.refl true
private theorem margin361 : marginCheck 13 (adjData adj361) scaled361.toList = true := Eq.refl true
private def vertices361 : Vector code361.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code361.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code361.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code361.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code361.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code361.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code361.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code361.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code361.extra 0))⟩]
private def edges361 : List (code361.Vertex × code361.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code361.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code361.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code361.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code361.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code361.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code361.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code361.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code361.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code361.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code361.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code361.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code361.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code361.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code361.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code361.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code361.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code361.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code361.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code361.extra 3))⟩, Sum.inl 2)]
private theorem increasing361 : MostafaCompact.increasing (vertices361.toList.map (vertexKey code361)) = true := Eq.refl true
private theorem verticesChecked361 : (letI := codeOrder code361; vertexVector code361.Vertex) = vertices361 :=
  vertexVector_of_increasing code361 vertices361 increasing361
private theorem edgesChecked361 : ((orderedEdges code361) == edges361) = true := Eq.refl true
private theorem adjRaw361 : ((predecessorsFrom code361 vertices361 edges361).toList == adj361.toList) = true := Eq.refl true
private theorem adjChecked361 : (letI := codeOrder code361; indexedPredecessors code361.graph) = adj361 := by
  rw [← predecessorsFrom_eq, verticesChecked361, beq_iff_eq.mp edgesChecked361]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw361)
private theorem checked361 :
    4 * codeD code361 < (Fintype.card code361.Vertex - 6) * codeC code361 :=
  MostafaFinal.strict_of_compact code361 adj361 witness361 scaled361 6
    adjChecked361.symm bfs361 scores361 margin361

private theorem key361 : MostafaFinal.ScoresOn 3 [[38, 288, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code361 [38, 288, 290, 290] (Eq.refl [38, 288, 290, 290]) (by decide) (by decide +kernel) checked361

def keys : List (List ℕ) := [[34, 290, 291, 291],
  [35, 288, 290, 293],
  [35, 288, 291, 292],
  [35, 289, 289, 293],
  [35, 289, 290, 292],
  [35, 289, 291, 291],
  [35, 290, 290, 291],
  [36, 288, 290, 292],
  [36, 288, 291, 291],
  [36, 289, 289, 292],
  [36, 289, 290, 291],
  [36, 290, 290, 290],
  [37, 288, 290, 291],
  [37, 289, 289, 291],
  [37, 289, 290, 290],
  [38, 288, 290, 290]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key346, MostafaFinal.scoresOn_append.mpr
        ⟨key347, MostafaFinal.scoresOn_append.mpr
          ⟨key348, MostafaFinal.scoresOn_append.mpr
            ⟨key349, MostafaFinal.scoresOn_append.mpr
              ⟨key350, MostafaFinal.scoresOn_append.mpr
                ⟨key351, MostafaFinal.scoresOn_append.mpr
                  ⟨key352, MostafaFinal.scoresOn_append.mpr
                    ⟨key353, MostafaFinal.scoresOn_append.mpr
                      ⟨key354, MostafaFinal.scoresOn_append.mpr
                        ⟨key355, MostafaFinal.scoresOn_append.mpr
                          ⟨key356, MostafaFinal.scoresOn_append.mpr
                            ⟨key357, MostafaFinal.scoresOn_append.mpr
                              ⟨key358, MostafaFinal.scoresOn_append.mpr
                                ⟨key359, MostafaFinal.scoresOn_append.mpr
                                  ⟨key360, key361⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At346N16
