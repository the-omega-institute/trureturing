/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At362N2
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
namespace Orbit3At362N2

private def code362 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[6, 1, 1, 2].get⟩
private def adj362 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 10, 12], [2, 4], [3, 8], [2, 4], [6, 11], [2, 10], [4, 9], [8, 12], [4, 11]]
private def witness362 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (9, 2), (2, 1), (7, 1), (8, 1), (3, 1), (8, 1), (4, 1), (9, 1), (8, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (8, 2), (1, 1), (6, 1), (7, 1), (2, 1), (7, 1), (3, 1), (8, 1), (7, 1), (4, 1), (5, 1)], #v[(9, 2), (8, 2), (0, 1), (7, 2), (2, 2), (1, 1), (6, 2), (1, 1), (5, 2), (1, 1), (2, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (7, 2), (0, 1), (5, 1), (6, 1), (1, 1), (6, 1), (2, 1), (7, 1), (6, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 2), (5, 1), (0, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (2, 2), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (6, 2), (1, 1), (4, 1), (5, 1), (0, 1), (5, 1), (1, 1), (6, 1), (5, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (2, 2), (5, 1), (0, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (5, 2), (2, 1), (3, 1), (4, 1), (1, 1), (4, 1), (0, 1), (5, 1), (4, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 1), (2, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 2), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled362 : Vector Nat 13 := #v[0, 22, 5, 40, 75, 8, 54, 8, 64, 2, 16, 70, 72]
private theorem bfs362 : bfsCheck 13 (adjData adj362) (witnessData witness362) = true := Eq.refl true
private theorem scores362 : scoresCheck 13 2 (witnessData witness362) scaled362.toList = true := Eq.refl true
private theorem margin362 : marginCheck 13 (adjData adj362) scaled362.toList = true := Eq.refl true
private def vertices362 : Vector code362.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code362.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code362.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code362.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code362.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code362.extra 0))⟩]
private def edges362 : List (code362.Vertex × code362.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code362.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code362.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code362.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code362.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code362.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code362.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code362.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code362.extra 3))⟩, Sum.inl 2)]
private theorem increasing362 : MostafaCompact.increasing (vertices362.toList.map (vertexKey code362)) = true := Eq.refl true
private theorem verticesChecked362 : (letI := codeOrder code362; vertexVector code362.Vertex) = vertices362 :=
  vertexVector_of_increasing code362 vertices362 increasing362
private theorem edgesChecked362 : ((orderedEdges code362) == edges362) = true := Eq.refl true
private theorem adjRaw362 : ((predecessorsFrom code362 vertices362 edges362).toList == adj362.toList) = true := Eq.refl true
private theorem adjChecked362 : (letI := codeOrder code362; indexedPredecessors code362.graph) = adj362 := by
  rw [← predecessorsFrom_eq, verticesChecked362, beq_iff_eq.mp edgesChecked362]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw362)
private theorem checked362 :
    4 * codeD code362 < (Fintype.card code362.Vertex - 6) * codeC code362 :=
  MostafaFinal.strict_of_compact code362 adj362 witness362 scaled362 2
    adjChecked362.symm bfs362 scores362 margin362

private theorem key362 : MostafaFinal.ScoresOn 3 [[38, 289, 289, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code362 [38, 289, 289, 290] (Eq.refl [38, 289, 289, 290]) (by decide) (by decide +kernel) checked362


private def code363 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[7, 1, 1, 1].get⟩
private def adj363 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 9, 12], [2, 4], [3, 8], [2, 4], [6, 10], [2, 4], [8, 11], [10, 12], [4, 11]]
private def witness363 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (10, 3), (2, 1), (8, 1), (9, 1), (3, 1), (9, 1), (4, 1), (9, 1), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (9, 3), (1, 1), (7, 1), (8, 1), (2, 1), (8, 1), (3, 1), (8, 1), (4, 1), (5, 1), (6, 1)], #v[(10, 3), (9, 3), (0, 1), (8, 3), (2, 3), (1, 1), (7, 3), (1, 1), (6, 3), (1, 1), (5, 3), (4, 3), (3, 3)], #v[(2, 1), (1, 1), (8, 3), (0, 1), (6, 1), (7, 1), (1, 1), (7, 1), (2, 1), (7, 1), (3, 1), (4, 1), (5, 1)], #v[(8, 1), (7, 1), (2, 3), (6, 1), (0, 1), (1, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (0, 1), (6, 1), (2, 2), (5, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (7, 3), (1, 1), (5, 1), (6, 1), (0, 1), (6, 1), (1, 1), (6, 1), (2, 1), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (2, 2), (6, 1), (0, 1), (5, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (6, 3), (2, 1), (4, 1), (5, 1), (1, 1), (5, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (2, 2), (6, 1), (2, 2), (5, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 3), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 3), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 3), (5, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled363 : Vector Nat 13 := #v[0, 66, 9, 120, 201, 18, 162, 18, 192, 18, 210, 216, 210]
private theorem bfs363 : bfsCheck 13 (adjData adj363) (witnessData witness363) = true := Eq.refl true
private theorem scores363 : scoresCheck 13 6 (witnessData witness363) scaled363.toList = true := Eq.refl true
private theorem margin363 : marginCheck 13 (adjData adj363) scaled363.toList = true := Eq.refl true
private def vertices363 : Vector code363.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code363.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code363.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code363.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code363.extra 0))⟩]
private def edges363 : List (code363.Vertex × code363.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code363.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code363.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code363.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code363.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code363.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code363.extra 3))⟩, Sum.inl 2)]
private theorem increasing363 : MostafaCompact.increasing (vertices363.toList.map (vertexKey code363)) = true := Eq.refl true
private theorem verticesChecked363 : (letI := codeOrder code363; vertexVector code363.Vertex) = vertices363 :=
  vertexVector_of_increasing code363 vertices363 increasing363
private theorem edgesChecked363 : ((orderedEdges code363) == edges363) = true := Eq.refl true
private theorem adjRaw363 : ((predecessorsFrom code363 vertices363 edges363).toList == adj363.toList) = true := Eq.refl true
private theorem adjChecked363 : (letI := codeOrder code363; indexedPredecessors code363.graph) = adj363 := by
  rw [← predecessorsFrom_eq, verticesChecked363, beq_iff_eq.mp edgesChecked363]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw363)
private theorem checked363 :
    4 * codeD code363 < (Fintype.card code363.Vertex - 6) * codeC code363 :=
  MostafaFinal.strict_of_compact code363 adj363 witness363 scaled363 6
    adjChecked363.symm bfs363 scores363 margin363

private theorem key363 : MostafaFinal.ScoresOn 3 [[39, 289, 289, 289]] :=
  MostafaFinal.scoresOn_singleton_of_serial code363 [39, 289, 289, 289] (Eq.refl [39, 289, 289, 289]) (by decide) (by decide +kernel) checked363

def keys : List (List ℕ) := [[38, 289, 289, 290],
  [39, 289, 289, 289]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key362, key363⟩

end Orbit3At362N2
