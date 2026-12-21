/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At0N2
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
namespace Orbit3At0N2


private def code1 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 2, 5].get⟩
private def adj1 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 4, 5, 9], [1, 4], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [2, 8]]
private def witness1 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 4), (4, 2), (3, 2)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (5, 4), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled1 : Vector Nat 10 := #v[0, 44, 92, 4, 12, 32, 16, 8, 16, 32]
private theorem bfs1 : bfsCheck 10 (adjData adj1) (witnessData witness1) = true := Eq.refl true
private theorem scores1 : scoresCheck 10 4 (witnessData witness1) scaled1.toList = true := Eq.refl true
private theorem margin1 : marginCheck 10 (adjData adj1) scaled1.toList = true := Eq.refl true
private def vertices1 : Vector code1.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1.extra 3))⟩]
private def edges1 : List (code1.Vertex × code1.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inl 2)]
private theorem increasing1 : MostafaCompact.increasing (vertices1.toList.map (vertexKey code1)) = true := Eq.refl true
private theorem verticesChecked1 : (letI := codeOrder code1; vertexVector code1.Vertex) = vertices1 :=
  vertexVector_of_increasing code1 vertices1 increasing1
private theorem edgesChecked1 : ((orderedEdges code1) == edges1) = true := Eq.refl true
private theorem adjRaw1 : ((predecessorsFrom code1 vertices1 edges1).toList == adj1.toList) = true := Eq.refl true
private theorem adjChecked1 : (letI := codeOrder code1; indexedPredecessors code1.graph) = adj1 := by
  rw [← predecessorsFrom_eq, verticesChecked1, beq_iff_eq.mp edgesChecked1]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1)
private theorem checked1 :
    4 * codeD code1 < (Fintype.card code1.Vertex - 6) * codeC code1 :=
  MostafaFinal.strict_of_compact code1 adj1 witness1 scaled1 4
    adjChecked1.symm bfs1 scores1 margin1

private theorem key1 : MostafaFinal.ScoresOn 3 [[16, 288, 290, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code1 [16, 288, 290, 549] (Eq.refl [16, 288, 290, 549]) (by decide) (by decide +kernel) checked1

def keys : List (List ℕ) := [[16, 288, 290, 549]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact key1

end Orbit3At0N2
