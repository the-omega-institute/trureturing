/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At314N16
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
namespace Orbit3At314N16

private def code314 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[5, 0, 2, 2].get⟩
private def adj314 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 9], [1, 5], [2, 7, 10, 11], [3, 8], [2, 7], [4, 6], [5, 11], [2, 10], [4, 9], [4, 8]]
private def witness314 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (6, 1), (3, 1), (8, 2), (7, 1), (4, 1), (8, 2), (7, 1), (5, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (5, 1), (2, 1), (7, 2), (6, 1), (3, 1), (7, 2), (6, 1), (4, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (1, 1), (6, 2), (5, 1), (2, 1), (6, 2), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 2), (1, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(8, 2), (7, 2), (1, 1), (6, 2), (2, 2), (5, 2), (0, 1), (1, 1), (4, 2), (2, 1), (3, 3), (3, 2)], #v[(7, 1), (6, 1), (2, 2), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 3), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(8, 2), (7, 2), (1, 1), (6, 2), (2, 2), (5, 2), (2, 1), (3, 3), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(7, 1), (6, 1), (2, 2), (5, 1), (1, 1), (4, 1), (3, 3), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled314 : Vector Nat 12 := #v[0, 60, 56, 108, 200, 144, 5, 23, 168, 5, 23, 180]
private theorem bfs314 : bfsCheck 12 (adjData adj314) (witnessData witness314) = true := Eq.refl true
private theorem scores314 : scoresCheck 12 6 (witnessData witness314) scaled314.toList = true := Eq.refl true
private theorem margin314 : marginCheck 12 (adjData adj314) scaled314.toList = true := Eq.refl true
private def vertices314 : Vector code314.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code314.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code314.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code314.extra 0))⟩]
private def edges314 : List (code314.Vertex × code314.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code314.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code314.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code314.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code314.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code314.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code314.extra 3))⟩, Sum.inl 2)]
private theorem increasing314 : MostafaCompact.increasing (vertices314.toList.map (vertexKey code314)) = true := Eq.refl true
private theorem verticesChecked314 : (letI := codeOrder code314; vertexVector code314.Vertex) = vertices314 :=
  vertexVector_of_increasing code314 vertices314 increasing314
private theorem edgesChecked314 : ((orderedEdges code314) == edges314) = true := Eq.refl true
private theorem adjRaw314 : ((predecessorsFrom code314 vertices314 edges314).toList == adj314.toList) = true := Eq.refl true
private theorem adjChecked314 : (letI := codeOrder code314; indexedPredecessors code314.graph) = adj314 := by
  rw [← predecessorsFrom_eq, verticesChecked314, beq_iff_eq.mp edgesChecked314]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw314)
private theorem checked314 :
    4 * codeD code314 < (Fintype.card code314.Vertex - 6) * codeC code314 :=
  MostafaFinal.strict_of_compact code314 adj314 witness314 scaled314 6
    adjChecked314.symm bfs314 scores314 margin314

private theorem key314 : MostafaFinal.ScoresOn 3 [[37, 288, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code314 [37, 288, 290, 290] (Eq.refl [37, 288, 290, 290]) (by decide) (by decide +kernel) checked314


private def code315 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[5, 1, 1, 2].get⟩
private def adj315 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 10, 11], [2, 4], [3, 8], [2, 4], [6, 11], [2, 10], [4, 9], [4, 8]]
private def witness315 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (8, 2), (2, 1), (6, 1), (7, 1), (3, 1), (7, 1), (4, 1), (8, 1), (7, 1), (5, 1)], #v[(1, 1), (0, 1), (7, 2), (1, 1), (5, 1), (6, 1), (2, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1)], #v[(8, 2), (7, 2), (0, 1), (6, 2), (2, 2), (1, 1), (5, 2), (1, 1), (4, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (6, 2), (0, 1), (4, 1), (5, 1), (1, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 2), (4, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 2), (1, 1), (3, 1), (4, 1), (0, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]
private def scaled315 : Vector Nat 12 := #v[0, 20, 5, 36, 65, 7, 48, 7, 56, 2, 14, 60]
private theorem bfs315 : bfsCheck 12 (adjData adj315) (witnessData witness315) = true := Eq.refl true
private theorem scores315 : scoresCheck 12 2 (witnessData witness315) scaled315.toList = true := Eq.refl true
private theorem margin315 : marginCheck 12 (adjData adj315) scaled315.toList = true := Eq.refl true
private def vertices315 : Vector code315.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code315.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code315.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code315.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code315.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code315.extra 0))⟩]
private def edges315 : List (code315.Vertex × code315.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code315.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code315.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code315.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code315.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code315.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code315.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code315.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code315.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code315.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code315.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code315.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code315.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code315.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code315.extra 3))⟩, Sum.inl 2)]
private theorem increasing315 : MostafaCompact.increasing (vertices315.toList.map (vertexKey code315)) = true := Eq.refl true
private theorem verticesChecked315 : (letI := codeOrder code315; vertexVector code315.Vertex) = vertices315 :=
  vertexVector_of_increasing code315 vertices315 increasing315
private theorem edgesChecked315 : ((orderedEdges code315) == edges315) = true := Eq.refl true
private theorem adjRaw315 : ((predecessorsFrom code315 vertices315 edges315).toList == adj315.toList) = true := Eq.refl true
private theorem adjChecked315 : (letI := codeOrder code315; indexedPredecessors code315.graph) = adj315 := by
  rw [← predecessorsFrom_eq, verticesChecked315, beq_iff_eq.mp edgesChecked315]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw315)
private theorem checked315 :
    4 * codeD code315 < (Fintype.card code315.Vertex - 6) * codeC code315 :=
  MostafaFinal.strict_of_compact code315 adj315 witness315 scaled315 2
    adjChecked315.symm bfs315 scores315 margin315

private theorem key315 : MostafaFinal.ScoresOn 3 [[37, 289, 289, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code315 [37, 289, 289, 290] (Eq.refl [37, 289, 289, 290]) (by decide) (by decide +kernel) checked315


private def code316 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[6, 1, 1, 1].get⟩
private def adj316 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 9, 11], [2, 4], [3, 8], [2, 4], [6, 10], [2, 4], [8, 11], [4, 10]]
private def witness316 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (9, 3), (2, 1), (7, 1), (8, 1), (3, 1), (8, 1), (4, 1), (8, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (8, 3), (1, 1), (6, 1), (7, 1), (2, 1), (7, 1), (3, 1), (7, 1), (4, 1), (5, 1)], #v[(9, 3), (8, 3), (0, 1), (7, 3), (2, 3), (1, 1), (6, 3), (1, 1), (5, 3), (1, 1), (4, 3), (3, 3)], #v[(2, 1), (1, 1), (7, 3), (0, 1), (5, 1), (6, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 3), (5, 1), (0, 1), (1, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (2, 2), (4, 1), (2, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (6, 3), (1, 1), (4, 1), (5, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (2, 2), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (5, 3), (2, 1), (3, 1), (4, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (2, 2), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 3), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 3), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled316 : Vector Nat 12 := #v[0, 60, 9, 108, 177, 16, 144, 16, 168, 16, 180, 180]
private theorem bfs316 : bfsCheck 12 (adjData adj316) (witnessData witness316) = true := Eq.refl true
private theorem scores316 : scoresCheck 12 6 (witnessData witness316) scaled316.toList = true := Eq.refl true
private theorem margin316 : marginCheck 12 (adjData adj316) scaled316.toList = true := Eq.refl true
private def vertices316 : Vector code316.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code316.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code316.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code316.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code316.extra 0))⟩]
private def edges316 : List (code316.Vertex × code316.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code316.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code316.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code316.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code316.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code316.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code316.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code316.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code316.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code316.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code316.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code316.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code316.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code316.extra 3))⟩, Sum.inl 2)]
private theorem increasing316 : MostafaCompact.increasing (vertices316.toList.map (vertexKey code316)) = true := Eq.refl true
private theorem verticesChecked316 : (letI := codeOrder code316; vertexVector code316.Vertex) = vertices316 :=
  vertexVector_of_increasing code316 vertices316 increasing316
private theorem edgesChecked316 : ((orderedEdges code316) == edges316) = true := Eq.refl true
private theorem adjRaw316 : ((predecessorsFrom code316 vertices316 edges316).toList == adj316.toList) = true := Eq.refl true
private theorem adjChecked316 : (letI := codeOrder code316; indexedPredecessors code316.graph) = adj316 := by
  rw [← predecessorsFrom_eq, verticesChecked316, beq_iff_eq.mp edgesChecked316]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw316)
private theorem checked316 :
    4 * codeD code316 < (Fintype.card code316.Vertex - 6) * codeC code316 :=
  MostafaFinal.strict_of_compact code316 adj316 witness316 scaled316 6
    adjChecked316.symm bfs316 scores316 margin316

private theorem key316 : MostafaFinal.ScoresOn 3 [[38, 289, 289, 289]] :=
  MostafaFinal.scoresOn_singleton_of_serial code316 [38, 289, 289, 289] (Eq.refl [38, 289, 289, 289]) (by decide) (by decide +kernel) checked316


private def code317 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 2, 8].get⟩
private def adj317 : Vector (List (Fin 13)) 13 := #v[[2], [2, 3, 5], [0, 1, 4, 12], [1, 4], [2, 3], [1, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness317 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 2), (4, 1), (5, 2), (5, 1), (6, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (5, 2), (4, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 2), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled317 : Vector Nat 13 := #v[0, 134, 176, 14, 17, 99, 81, 63, 50, 53, 69, 87, 105]
private theorem bfs317 : bfsCheck 13 (adjData adj317) (witnessData witness317) = true := Eq.refl true
private theorem scores317 : scoresCheck 13 6 (witnessData witness317) scaled317.toList = true := Eq.refl true
private theorem margin317 : marginCheck 13 (adjData adj317) scaled317.toList = true := Eq.refl true
private def vertices317 : Vector code317.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code317.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code317.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨7, by decide⟩ : Fin (code317.extra 3))⟩]
private def edges317 : List (code317.Vertex × code317.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code317.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code317.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code317.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code317.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code317.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code317.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code317.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code317.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code317.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code317.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code317.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inr ⟨3, (⟨7, by decide⟩ : Fin (code317.extra 3))⟩), (Sum.inr ⟨3, (⟨7, by decide⟩ : Fin (code317.extra 3))⟩, Sum.inl 2)]
private theorem increasing317 : MostafaCompact.increasing (vertices317.toList.map (vertexKey code317)) = true := Eq.refl true
private theorem verticesChecked317 : (letI := codeOrder code317; vertexVector code317.Vertex) = vertices317 :=
  vertexVector_of_increasing code317 vertices317 increasing317
private theorem edgesChecked317 : ((orderedEdges code317) == edges317) = true := Eq.refl true
private theorem adjRaw317 : ((predecessorsFrom code317 vertices317 edges317).toList == adj317.toList) = true := Eq.refl true
private theorem adjChecked317 : (letI := codeOrder code317; indexedPredecessors code317.graph) = adj317 := by
  rw [← predecessorsFrom_eq, verticesChecked317, beq_iff_eq.mp edgesChecked317]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw317)
private theorem checked317 :
    4 * codeD code317 < (Fintype.card code317.Vertex - 6) * codeC code317 :=
  MostafaFinal.strict_of_compact code317 adj317 witness317 scaled317 6
    adjChecked317.symm bfs317 scores317 margin317

private theorem key317 : MostafaFinal.ScoresOn 3 [[32, 288, 290, 296]] :=
  MostafaFinal.scoresOn_singleton_of_serial code317 [32, 288, 290, 296] (Eq.refl [32, 288, 290, 296]) (by decide) (by decide +kernel) checked317


private def code318 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 3, 7].get⟩
private def adj318 : Vector (List (Fin 13)) 13 := #v[[2], [2, 3, 6], [0, 1, 5, 12], [1, 4], [3, 5], [2, 4], [1, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness318 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled318 : Vector Nat 13 := #v[0, 49, 63, 9, 2, 11, 31, 23, 15, 12, 17, 25, 33]
private theorem bfs318 : bfsCheck 13 (adjData adj318) (witnessData witness318) = true := Eq.refl true
private theorem scores318 : scoresCheck 13 2 (witnessData witness318) scaled318.toList = true := Eq.refl true
private theorem margin318 : marginCheck 13 (adjData adj318) scaled318.toList = true := Eq.refl true
private def vertices318 : Vector code318.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code318.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code318.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code318.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code318.extra 3))⟩]
private def edges318 : List (code318.Vertex × code318.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code318.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code318.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code318.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code318.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code318.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code318.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code318.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code318.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code318.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code318.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code318.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code318.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code318.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code318.extra 3))⟩, Sum.inl 2)]
private theorem increasing318 : MostafaCompact.increasing (vertices318.toList.map (vertexKey code318)) = true := Eq.refl true
private theorem verticesChecked318 : (letI := codeOrder code318; vertexVector code318.Vertex) = vertices318 :=
  vertexVector_of_increasing code318 vertices318 increasing318
private theorem edgesChecked318 : ((orderedEdges code318) == edges318) = true := Eq.refl true
private theorem adjRaw318 : ((predecessorsFrom code318 vertices318 edges318).toList == adj318.toList) = true := Eq.refl true
private theorem adjChecked318 : (letI := codeOrder code318; indexedPredecessors code318.graph) = adj318 := by
  rw [← predecessorsFrom_eq, verticesChecked318, beq_iff_eq.mp edgesChecked318]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw318)
private theorem checked318 :
    4 * codeD code318 < (Fintype.card code318.Vertex - 6) * codeC code318 :=
  MostafaFinal.strict_of_compact code318 adj318 witness318 scaled318 2
    adjChecked318.symm bfs318 scores318 margin318

private theorem key318 : MostafaFinal.ScoresOn 3 [[32, 288, 291, 295]] :=
  MostafaFinal.scoresOn_singleton_of_serial code318 [32, 288, 291, 295] (Eq.refl [32, 288, 291, 295]) (by decide) (by decide +kernel) checked318


private def code319 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 4, 6].get⟩
private def adj319 : Vector (List (Fin 13)) 13 := #v[[2], [2, 3, 7], [0, 1, 6, 12], [1, 4], [3, 5], [4, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness319 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (3, 1), (4, 2), (4, 1), (5, 1), (6, 3), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 2), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled319 : Vector Nat 13 := #v[0, 158, 200, 51, 20, 23, 57, 84, 54, 32, 35, 60, 90]
private theorem bfs319 : bfsCheck 13 (adjData adj319) (witnessData witness319) = true := Eq.refl true
private theorem scores319 : scoresCheck 13 6 (witnessData witness319) scaled319.toList = true := Eq.refl true
private theorem margin319 : marginCheck 13 (adjData adj319) scaled319.toList = true := Eq.refl true
private def vertices319 : Vector code319.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code319.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code319.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code319.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code319.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code319.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code319.extra 3))⟩]
private def edges319 : List (code319.Vertex × code319.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code319.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code319.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code319.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code319.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code319.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code319.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code319.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code319.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code319.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code319.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code319.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code319.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code319.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code319.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code319.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code319.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code319.extra 3))⟩, Sum.inl 2)]
private theorem increasing319 : MostafaCompact.increasing (vertices319.toList.map (vertexKey code319)) = true := Eq.refl true
private theorem verticesChecked319 : (letI := codeOrder code319; vertexVector code319.Vertex) = vertices319 :=
  vertexVector_of_increasing code319 vertices319 increasing319
private theorem edgesChecked319 : ((orderedEdges code319) == edges319) = true := Eq.refl true
private theorem adjRaw319 : ((predecessorsFrom code319 vertices319 edges319).toList == adj319.toList) = true := Eq.refl true
private theorem adjChecked319 : (letI := codeOrder code319; indexedPredecessors code319.graph) = adj319 := by
  rw [← predecessorsFrom_eq, verticesChecked319, beq_iff_eq.mp edgesChecked319]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw319)
private theorem checked319 :
    4 * codeD code319 < (Fintype.card code319.Vertex - 6) * codeC code319 :=
  MostafaFinal.strict_of_compact code319 adj319 witness319 scaled319 6
    adjChecked319.symm bfs319 scores319 margin319

private theorem key319 : MostafaFinal.ScoresOn 3 [[32, 288, 292, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code319 [32, 288, 292, 294] (Eq.refl [32, 288, 292, 294]) (by decide) (by decide +kernel) checked319


private def code320 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 5, 5].get⟩
private def adj320 : Vector (List (Fin 13)) 13 := #v[[2], [2, 3, 7], [0, 1, 11, 12], [1, 4], [3, 5], [4, 6], [5, 11], [1, 8], [7, 9], [8, 10], [9, 12], [2, 6], [2, 10]]
private def witness320 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]
private def scaled320 : Vector Nat 13 := #v[0, 53, 67, 23, 11, 6, 13, 23, 11, 6, 13, 25, 25]
private theorem bfs320 : bfsCheck 13 (adjData adj320) (witnessData witness320) = true := Eq.refl true
private theorem scores320 : scoresCheck 13 2 (witnessData witness320) scaled320.toList = true := Eq.refl true
private theorem margin320 : marginCheck 13 (adjData adj320) scaled320.toList = true := Eq.refl true
private def vertices320 : Vector code320.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code320.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code320.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code320.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code320.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code320.extra 3))⟩]
private def edges320 : List (code320.Vertex × code320.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code320.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code320.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code320.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code320.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code320.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code320.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code320.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code320.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code320.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code320.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code320.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code320.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code320.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code320.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code320.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code320.extra 3))⟩, Sum.inl 2)]
private theorem increasing320 : MostafaCompact.increasing (vertices320.toList.map (vertexKey code320)) = true := Eq.refl true
private theorem verticesChecked320 : (letI := codeOrder code320; vertexVector code320.Vertex) = vertices320 :=
  vertexVector_of_increasing code320 vertices320 increasing320
private theorem edgesChecked320 : ((orderedEdges code320) == edges320) = true := Eq.refl true
private theorem adjRaw320 : ((predecessorsFrom code320 vertices320 edges320).toList == adj320.toList) = true := Eq.refl true
private theorem adjChecked320 : (letI := codeOrder code320; indexedPredecessors code320.graph) = adj320 := by
  rw [← predecessorsFrom_eq, verticesChecked320, beq_iff_eq.mp edgesChecked320]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw320)
private theorem checked320 :
    4 * codeD code320 < (Fintype.card code320.Vertex - 6) * codeC code320 :=
  MostafaFinal.strict_of_compact code320 adj320 witness320 scaled320 2
    adjChecked320.symm bfs320 scores320 margin320

private theorem key320 : MostafaFinal.ScoresOn 3 [[32, 288, 293, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code320 [32, 288, 293, 293] (Eq.refl [32, 288, 293, 293]) (by decide) (by decide +kernel) checked320


private def code321 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 1, 8].get⟩
private def adj321 : Vector (List (Fin 13)) 13 := #v[[2], [3, 4, 5], [0, 3, 4, 12], [1, 2], [1, 2], [1, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness321 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2)], #v[(1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(6, 2), (3, 1), (5, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (4, 1), (5, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (5, 2), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled321 : Vector Nat 13 := #v[0, 35, 51, 14, 14, 30, 26, 22, 20, 22, 26, 30, 34]
private theorem bfs321 : bfsCheck 13 (adjData adj321) (witnessData witness321) = true := Eq.refl true
private theorem scores321 : scoresCheck 13 2 (witnessData witness321) scaled321.toList = true := Eq.refl true
private theorem margin321 : marginCheck 13 (adjData adj321) scaled321.toList = true := Eq.refl true
private def vertices321 : Vector code321.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code321.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code321.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨7, by decide⟩ : Fin (code321.extra 3))⟩]
private def edges321 : List (code321.Vertex × code321.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code321.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code321.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code321.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code321.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code321.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code321.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code321.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code321.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code321.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code321.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code321.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inr ⟨3, (⟨7, by decide⟩ : Fin (code321.extra 3))⟩), (Sum.inr ⟨3, (⟨7, by decide⟩ : Fin (code321.extra 3))⟩, Sum.inl 2)]
private theorem increasing321 : MostafaCompact.increasing (vertices321.toList.map (vertexKey code321)) = true := Eq.refl true
private theorem verticesChecked321 : (letI := codeOrder code321; vertexVector code321.Vertex) = vertices321 :=
  vertexVector_of_increasing code321 vertices321 increasing321
private theorem edgesChecked321 : ((orderedEdges code321) == edges321) = true := Eq.refl true
private theorem adjRaw321 : ((predecessorsFrom code321 vertices321 edges321).toList == adj321.toList) = true := Eq.refl true
private theorem adjChecked321 : (letI := codeOrder code321; indexedPredecessors code321.graph) = adj321 := by
  rw [← predecessorsFrom_eq, verticesChecked321, beq_iff_eq.mp edgesChecked321]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw321)
private theorem checked321 :
    4 * codeD code321 < (Fintype.card code321.Vertex - 6) * codeC code321 :=
  MostafaFinal.strict_of_compact code321 adj321 witness321 scaled321 2
    adjChecked321.symm bfs321 scores321 margin321

private theorem key321 : MostafaFinal.ScoresOn 3 [[32, 289, 289, 296]] :=
  MostafaFinal.scoresOn_singleton_of_serial code321 [32, 289, 289, 296] (Eq.refl [32, 289, 289, 296]) (by decide) (by decide +kernel) checked321


private def code322 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 2, 7].get⟩
private def adj322 : Vector (List (Fin 13)) 13 := #v[[2], [3, 4, 6], [0, 3, 5, 12], [1, 2], [1, 5], [2, 4], [1, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness322 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 2), (3, 1), (5, 2), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled322 : Vector Nat 13 := #v[0, 37, 54, 23, 8, 10, 29, 23, 18, 17, 21, 27, 33]
private theorem bfs322 : bfsCheck 13 (adjData adj322) (witnessData witness322) = true := Eq.refl true
private theorem scores322 : scoresCheck 13 2 (witnessData witness322) scaled322.toList = true := Eq.refl true
private theorem margin322 : marginCheck 13 (adjData adj322) scaled322.toList = true := Eq.refl true
private def vertices322 : Vector code322.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code322.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code322.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code322.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code322.extra 3))⟩]
private def edges322 : List (code322.Vertex × code322.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code322.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code322.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code322.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code322.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code322.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code322.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code322.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code322.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code322.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code322.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code322.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code322.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code322.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code322.extra 3))⟩, Sum.inl 2)]
private theorem increasing322 : MostafaCompact.increasing (vertices322.toList.map (vertexKey code322)) = true := Eq.refl true
private theorem verticesChecked322 : (letI := codeOrder code322; vertexVector code322.Vertex) = vertices322 :=
  vertexVector_of_increasing code322 vertices322 increasing322
private theorem edgesChecked322 : ((orderedEdges code322) == edges322) = true := Eq.refl true
private theorem adjRaw322 : ((predecessorsFrom code322 vertices322 edges322).toList == adj322.toList) = true := Eq.refl true
private theorem adjChecked322 : (letI := codeOrder code322; indexedPredecessors code322.graph) = adj322 := by
  rw [← predecessorsFrom_eq, verticesChecked322, beq_iff_eq.mp edgesChecked322]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw322)
private theorem checked322 :
    4 * codeD code322 < (Fintype.card code322.Vertex - 6) * codeC code322 :=
  MostafaFinal.strict_of_compact code322 adj322 witness322 scaled322 2
    adjChecked322.symm bfs322 scores322 margin322

private theorem key322 : MostafaFinal.ScoresOn 3 [[32, 289, 290, 295]] :=
  MostafaFinal.scoresOn_singleton_of_serial code322 [32, 289, 290, 295] (Eq.refl [32, 289, 290, 295]) (by decide) (by decide +kernel) checked322


private def code323 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 3, 6].get⟩
private def adj323 : Vector (List (Fin 13)) 13 := #v[[2], [3, 4, 7], [0, 3, 6, 12], [1, 2], [1, 5], [4, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness323 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled323 : Vector Nat 13 := #v[0, 41, 58, 25, 12, 9, 15, 26, 18, 14, 16, 22, 30]
private theorem bfs323 : bfsCheck 13 (adjData adj323) (witnessData witness323) = true := Eq.refl true
private theorem scores323 : scoresCheck 13 2 (witnessData witness323) scaled323.toList = true := Eq.refl true
private theorem margin323 : marginCheck 13 (adjData adj323) scaled323.toList = true := Eq.refl true
private def vertices323 : Vector code323.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code323.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code323.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code323.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code323.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code323.extra 3))⟩]
private def edges323 : List (code323.Vertex × code323.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code323.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code323.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code323.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code323.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code323.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code323.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code323.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code323.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code323.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code323.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code323.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code323.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code323.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code323.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code323.extra 3))⟩, Sum.inl 2)]
private theorem increasing323 : MostafaCompact.increasing (vertices323.toList.map (vertexKey code323)) = true := Eq.refl true
private theorem verticesChecked323 : (letI := codeOrder code323; vertexVector code323.Vertex) = vertices323 :=
  vertexVector_of_increasing code323 vertices323 increasing323
private theorem edgesChecked323 : ((orderedEdges code323) == edges323) = true := Eq.refl true
private theorem adjRaw323 : ((predecessorsFrom code323 vertices323 edges323).toList == adj323.toList) = true := Eq.refl true
private theorem adjChecked323 : (letI := codeOrder code323; indexedPredecessors code323.graph) = adj323 := by
  rw [← predecessorsFrom_eq, verticesChecked323, beq_iff_eq.mp edgesChecked323]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw323)
private theorem checked323 :
    4 * codeD code323 < (Fintype.card code323.Vertex - 6) * codeC code323 :=
  MostafaFinal.strict_of_compact code323 adj323 witness323 scaled323 2
    adjChecked323.symm bfs323 scores323 margin323

private theorem key323 : MostafaFinal.ScoresOn 3 [[32, 289, 291, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code323 [32, 289, 291, 294] (Eq.refl [32, 289, 291, 294]) (by decide) (by decide +kernel) checked323


private def code324 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 4, 5].get⟩
private def adj324 : Vector (List (Fin 13)) 13 := #v[[2], [3, 4, 8], [0, 3, 7, 12], [1, 2], [1, 5], [4, 6], [5, 7], [2, 6], [1, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness324 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled324 : Vector Nat 13 := #v[0, 43, 60, 26, 16, 10, 12, 20, 22, 14, 12, 17, 26]
private theorem bfs324 : bfsCheck 13 (adjData adj324) (witnessData witness324) = true := Eq.refl true
private theorem scores324 : scoresCheck 13 2 (witnessData witness324) scaled324.toList = true := Eq.refl true
private theorem margin324 : marginCheck 13 (adjData adj324) scaled324.toList = true := Eq.refl true
private def vertices324 : Vector code324.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code324.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code324.extra 3))⟩]
private def edges324 : List (code324.Vertex × code324.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code324.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code324.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code324.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code324.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code324.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code324.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code324.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code324.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code324.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code324.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code324.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code324.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code324.extra 3))⟩, Sum.inl 2)]
private theorem increasing324 : MostafaCompact.increasing (vertices324.toList.map (vertexKey code324)) = true := Eq.refl true
private theorem verticesChecked324 : (letI := codeOrder code324; vertexVector code324.Vertex) = vertices324 :=
  vertexVector_of_increasing code324 vertices324 increasing324
private theorem edgesChecked324 : ((orderedEdges code324) == edges324) = true := Eq.refl true
private theorem adjRaw324 : ((predecessorsFrom code324 vertices324 edges324).toList == adj324.toList) = true := Eq.refl true
private theorem adjChecked324 : (letI := codeOrder code324; indexedPredecessors code324.graph) = adj324 := by
  rw [← predecessorsFrom_eq, verticesChecked324, beq_iff_eq.mp edgesChecked324]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw324)
private theorem checked324 :
    4 * codeD code324 < (Fintype.card code324.Vertex - 6) * codeC code324 :=
  MostafaFinal.strict_of_compact code324 adj324 witness324 scaled324 2
    adjChecked324.symm bfs324 scores324 margin324

private theorem key324 : MostafaFinal.ScoresOn 3 [[32, 289, 292, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code324 [32, 289, 292, 293] (Eq.refl [32, 289, 292, 293]) (by decide) (by decide +kernel) checked324


private def code325 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 2, 2, 6].get⟩
private def adj325 : Vector (List (Fin 13)) 13 := #v[[2], [3, 5, 7], [0, 4, 6, 12], [1, 4], [2, 3], [1, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness325 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(6, 3), (2, 1), (5, 3), (3, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 2), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (5, 3), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled325 : Vector Nat 13 := #v[0, 108, 164, 47, 53, 47, 53, 76, 58, 50, 56, 72, 92]
private theorem bfs325 : bfsCheck 13 (adjData adj325) (witnessData witness325) = true := Eq.refl true
private theorem scores325 : scoresCheck 13 6 (witnessData witness325) scaled325.toList = true := Eq.refl true
private theorem margin325 : marginCheck 13 (adjData adj325) scaled325.toList = true := Eq.refl true
private def vertices325 : Vector code325.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code325.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code325.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code325.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code325.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code325.extra 3))⟩]
private def edges325 : List (code325.Vertex × code325.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code325.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code325.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code325.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code325.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code325.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code325.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code325.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code325.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code325.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code325.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code325.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code325.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code325.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code325.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code325.extra 3))⟩, Sum.inl 2)]
private theorem increasing325 : MostafaCompact.increasing (vertices325.toList.map (vertexKey code325)) = true := Eq.refl true
private theorem verticesChecked325 : (letI := codeOrder code325; vertexVector code325.Vertex) = vertices325 :=
  vertexVector_of_increasing code325 vertices325 increasing325
private theorem edgesChecked325 : ((orderedEdges code325) == edges325) = true := Eq.refl true
private theorem adjRaw325 : ((predecessorsFrom code325 vertices325 edges325).toList == adj325.toList) = true := Eq.refl true
private theorem adjChecked325 : (letI := codeOrder code325; indexedPredecessors code325.graph) = adj325 := by
  rw [← predecessorsFrom_eq, verticesChecked325, beq_iff_eq.mp edgesChecked325]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw325)
private theorem checked325 :
    4 * codeD code325 < (Fintype.card code325.Vertex - 6) * codeC code325 :=
  MostafaFinal.strict_of_compact code325 adj325 witness325 scaled325 6
    adjChecked325.symm bfs325 scores325 margin325

private theorem key325 : MostafaFinal.ScoresOn 3 [[32, 290, 290, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code325 [32, 290, 290, 294] (Eq.refl [32, 290, 290, 294]) (by decide) (by decide +kernel) checked325


private def code326 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 2, 3, 5].get⟩
private def adj326 : Vector (List (Fin 13)) 13 := #v[[2], [3, 5, 8], [0, 4, 7, 12], [1, 4], [2, 3], [1, 6], [5, 7], [2, 6], [1, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness326 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled326 : Vector Nat 13 := #v[0, 35, 55, 18, 20, 14, 14, 18, 21, 16, 16, 20, 27]
private theorem bfs326 : bfsCheck 13 (adjData adj326) (witnessData witness326) = true := Eq.refl true
private theorem scores326 : scoresCheck 13 2 (witnessData witness326) scaled326.toList = true := Eq.refl true
private theorem margin326 : marginCheck 13 (adjData adj326) scaled326.toList = true := Eq.refl true
private def vertices326 : Vector code326.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code326.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code326.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code326.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code326.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code326.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code326.extra 3))⟩]
private def edges326 : List (code326.Vertex × code326.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code326.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code326.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code326.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code326.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code326.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code326.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code326.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code326.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code326.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code326.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code326.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code326.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code326.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code326.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code326.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code326.extra 3))⟩, Sum.inl 2)]
private theorem increasing326 : MostafaCompact.increasing (vertices326.toList.map (vertexKey code326)) = true := Eq.refl true
private theorem verticesChecked326 : (letI := codeOrder code326; vertexVector code326.Vertex) = vertices326 :=
  vertexVector_of_increasing code326 vertices326 increasing326
private theorem edgesChecked326 : ((orderedEdges code326) == edges326) = true := Eq.refl true
private theorem adjRaw326 : ((predecessorsFrom code326 vertices326 edges326).toList == adj326.toList) = true := Eq.refl true
private theorem adjChecked326 : (letI := codeOrder code326; indexedPredecessors code326.graph) = adj326 := by
  rw [← predecessorsFrom_eq, verticesChecked326, beq_iff_eq.mp edgesChecked326]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw326)
private theorem checked326 :
    4 * codeD code326 < (Fintype.card code326.Vertex - 6) * codeC code326 :=
  MostafaFinal.strict_of_compact code326 adj326 witness326 scaled326 2
    adjChecked326.symm bfs326 scores326 margin326

private theorem key326 : MostafaFinal.ScoresOn 3 [[32, 290, 291, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code326 [32, 290, 291, 293] (Eq.refl [32, 290, 291, 293]) (by decide) (by decide +kernel) checked326


private def code327 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 2, 4, 4].get⟩
private def adj327 : Vector (List (Fin 13)) 13 := #v[[2], [3, 5, 9], [0, 4, 8, 12], [1, 4], [2, 3], [1, 6], [5, 7], [6, 8], [2, 7], [1, 10], [9, 11], [10, 12], [2, 11]]
private def witness327 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled327 : Vector Nat 13 := #v[0, 110, 170, 58, 64, 53, 43, 49, 68, 53, 43, 49, 68]
private theorem bfs327 : bfsCheck 13 (adjData adj327) (witnessData witness327) = true := Eq.refl true
private theorem scores327 : scoresCheck 13 6 (witnessData witness327) scaled327.toList = true := Eq.refl true
private theorem margin327 : marginCheck 13 (adjData adj327) scaled327.toList = true := Eq.refl true
private def vertices327 : Vector code327.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code327.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code327.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code327.extra 3))⟩]
private def edges327 : List (code327.Vertex × code327.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code327.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code327.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code327.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code327.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code327.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code327.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code327.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code327.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code327.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code327.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code327.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code327.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code327.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code327.extra 3))⟩, Sum.inl 2)]
private theorem increasing327 : MostafaCompact.increasing (vertices327.toList.map (vertexKey code327)) = true := Eq.refl true
private theorem verticesChecked327 : (letI := codeOrder code327; vertexVector code327.Vertex) = vertices327 :=
  vertexVector_of_increasing code327 vertices327 increasing327
private theorem edgesChecked327 : ((orderedEdges code327) == edges327) = true := Eq.refl true
private theorem adjRaw327 : ((predecessorsFrom code327 vertices327 edges327).toList == adj327.toList) = true := Eq.refl true
private theorem adjChecked327 : (letI := codeOrder code327; indexedPredecessors code327.graph) = adj327 := by
  rw [← predecessorsFrom_eq, verticesChecked327, beq_iff_eq.mp edgesChecked327]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw327)
private theorem checked327 :
    4 * codeD code327 < (Fintype.card code327.Vertex - 6) * codeC code327 :=
  MostafaFinal.strict_of_compact code327 adj327 witness327 scaled327 6
    adjChecked327.symm bfs327 scores327 margin327

private theorem key327 : MostafaFinal.ScoresOn 3 [[32, 290, 292, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code327 [32, 290, 292, 292] (Eq.refl [32, 290, 292, 292]) (by decide) (by decide +kernel) checked327


private def code328 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 3, 3, 4].get⟩
private def adj328 : Vector (List (Fin 13)) 13 := #v[[2], [3, 6, 9], [0, 5, 8, 12], [1, 4], [3, 5], [2, 4], [1, 7], [6, 8], [2, 7], [1, 10], [9, 11], [10, 12], [2, 11]]
private def witness328 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled328 : Vector Nat 13 := #v[0, 33, 55, 16, 16, 20, 16, 16, 20, 18, 16, 18, 24]
private theorem bfs328 : bfsCheck 13 (adjData adj328) (witnessData witness328) = true := Eq.refl true
private theorem scores328 : scoresCheck 13 2 (witnessData witness328) scaled328.toList = true := Eq.refl true
private theorem margin328 : marginCheck 13 (adjData adj328) scaled328.toList = true := Eq.refl true
private def vertices328 : Vector code328.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code328.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code328.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code328.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code328.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code328.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code328.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code328.extra 3))⟩]
private def edges328 : List (code328.Vertex × code328.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code328.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code328.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code328.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code328.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code328.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code328.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code328.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code328.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code328.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code328.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code328.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code328.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code328.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code328.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code328.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code328.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code328.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code328.extra 3))⟩, Sum.inl 2)]
private theorem increasing328 : MostafaCompact.increasing (vertices328.toList.map (vertexKey code328)) = true := Eq.refl true
private theorem verticesChecked328 : (letI := codeOrder code328; vertexVector code328.Vertex) = vertices328 :=
  vertexVector_of_increasing code328 vertices328 increasing328
private theorem edgesChecked328 : ((orderedEdges code328) == edges328) = true := Eq.refl true
private theorem adjRaw328 : ((predecessorsFrom code328 vertices328 edges328).toList == adj328.toList) = true := Eq.refl true
private theorem adjChecked328 : (letI := codeOrder code328; indexedPredecessors code328.graph) = adj328 := by
  rw [← predecessorsFrom_eq, verticesChecked328, beq_iff_eq.mp edgesChecked328]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw328)
private theorem checked328 :
    4 * codeD code328 < (Fintype.card code328.Vertex - 6) * codeC code328 :=
  MostafaFinal.strict_of_compact code328 adj328 witness328 scaled328 2
    adjChecked328.symm bfs328 scores328 margin328

private theorem key328 : MostafaFinal.ScoresOn 3 [[32, 291, 291, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code328 [32, 291, 291, 292] (Eq.refl [32, 291, 291, 292]) (by decide) (by decide +kernel) checked328


private def code329 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 2, 7].get⟩
private def adj329 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 5, 12], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness329 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled329 : Vector Nat 13 := #v[0, 22, 44, 70, 4, 6, 30, 22, 14, 12, 18, 26, 34]
private theorem bfs329 : bfsCheck 13 (adjData adj329) (witnessData witness329) = true := Eq.refl true
private theorem scores329 : scoresCheck 13 2 (witnessData witness329) scaled329.toList = true := Eq.refl true
private theorem margin329 : marginCheck 13 (adjData adj329) scaled329.toList = true := Eq.refl true
private def vertices329 : Vector code329.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code329.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code329.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code329.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code329.extra 3))⟩]
private def edges329 : List (code329.Vertex × code329.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code329.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code329.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code329.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code329.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code329.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code329.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code329.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code329.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code329.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code329.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code329.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code329.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code329.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code329.extra 3))⟩, Sum.inl 2)]
private theorem increasing329 : MostafaCompact.increasing (vertices329.toList.map (vertexKey code329)) = true := Eq.refl true
private theorem verticesChecked329 : (letI := codeOrder code329; vertexVector code329.Vertex) = vertices329 :=
  vertexVector_of_increasing code329 vertices329 increasing329
private theorem edgesChecked329 : ((orderedEdges code329) == edges329) = true := Eq.refl true
private theorem adjRaw329 : ((predecessorsFrom code329 vertices329 edges329).toList == adj329.toList) = true := Eq.refl true
private theorem adjChecked329 : (letI := codeOrder code329; indexedPredecessors code329.graph) = adj329 := by
  rw [← predecessorsFrom_eq, verticesChecked329, beq_iff_eq.mp edgesChecked329]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw329)
private theorem checked329 :
    4 * codeD code329 < (Fintype.card code329.Vertex - 6) * codeC code329 :=
  MostafaFinal.strict_of_compact code329 adj329 witness329 scaled329 2
    adjChecked329.symm bfs329 scores329 margin329

private theorem key329 : MostafaFinal.ScoresOn 3 [[33, 288, 290, 295]] :=
  MostafaFinal.scoresOn_singleton_of_serial code329 [33, 288, 290, 295] (Eq.refl [33, 288, 290, 295]) (by decide) (by decide +kernel) checked329

def keys : List (List ℕ) := [[37, 288, 290, 290],
  [37, 289, 289, 290],
  [38, 289, 289, 289],
  [32, 288, 290, 296],
  [32, 288, 291, 295],
  [32, 288, 292, 294],
  [32, 288, 293, 293],
  [32, 289, 289, 296],
  [32, 289, 290, 295],
  [32, 289, 291, 294],
  [32, 289, 292, 293],
  [32, 290, 290, 294],
  [32, 290, 291, 293],
  [32, 290, 292, 292],
  [32, 291, 291, 292],
  [33, 288, 290, 295]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key314, MostafaFinal.scoresOn_append.mpr
        ⟨key315, MostafaFinal.scoresOn_append.mpr
          ⟨key316, MostafaFinal.scoresOn_append.mpr
            ⟨key317, MostafaFinal.scoresOn_append.mpr
              ⟨key318, MostafaFinal.scoresOn_append.mpr
                ⟨key319, MostafaFinal.scoresOn_append.mpr
                  ⟨key320, MostafaFinal.scoresOn_append.mpr
                    ⟨key321, MostafaFinal.scoresOn_append.mpr
                      ⟨key322, MostafaFinal.scoresOn_append.mpr
                        ⟨key323, MostafaFinal.scoresOn_append.mpr
                          ⟨key324, MostafaFinal.scoresOn_append.mpr
                            ⟨key325, MostafaFinal.scoresOn_append.mpr
                              ⟨key326, MostafaFinal.scoresOn_append.mpr
                                ⟨key327, MostafaFinal.scoresOn_append.mpr
                                  ⟨key328, key329⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At314N16
