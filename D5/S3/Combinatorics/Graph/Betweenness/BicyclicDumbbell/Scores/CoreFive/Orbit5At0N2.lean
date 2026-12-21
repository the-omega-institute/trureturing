/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At0N2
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
namespace Orbit5At0N2

private def code0 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 4].get, #v[2, 2, 3, 4, 4, 4].get, #v[0, 0, 0, 0, 2, 3].get⟩
private def adj0 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 4, 5], [3, 6, 7, 9], [3, 6], [4, 5], [4, 8], [7, 9], [4, 8]]
private def witness0 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(4, 2), (4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (2, 2), (4, 4), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled0 : Vector Nat 10 := #v[0, 0, 60, 80, 82, 8, 8, 14, 2, 14]
private theorem bfs0 : bfsCheck 10 (adjData adj0) (witnessData witness0) = true := Eq.refl true
private theorem scores0 : scoresCheck 10 4 (witnessData witness0) scaled0.toList = true := Eq.refl true
private theorem margin0 : marginCheck 10 (adjData adj0) scaled0.toList = true := Eq.refl true
private def vertices0 : Vector code0.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code0.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code0.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code0.extra 5))⟩]
private def edges0 : List (code0.Vertex × code0.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code0.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code0.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code0.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code0.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code0.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code0.extra 5))⟩, Sum.inl 4)]
private theorem increasing0 : MostafaCompact.increasing (vertices0.toList.map (vertexKey code0)) = true := Eq.refl true
private theorem verticesChecked0 : (letI := codeOrder code0; vertexVector code0.Vertex) = vertices0 :=
  vertexVector_of_increasing code0 vertices0 increasing0
private theorem edgesChecked0 : ((orderedEdges code0) == edges0) = true := Eq.refl true
private theorem adjRaw0 : ((predecessorsFrom code0 vertices0 edges0).toList == adj0.toList) = true := Eq.refl true
private theorem adjChecked0 : (letI := codeOrder code0; indexedPredecessors code0.graph) = adj0 := by
  rw [← predecessorsFrom_eq, verticesChecked0, beq_iff_eq.mp edgesChecked0]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw0)
private theorem checked0 :
    4 * codeD code0 < (Fintype.card code0.Vertex - 6) * codeC code0 :=
  MostafaFinal.strict_of_compact code0 adj0 witness0 scaled0 4
    adjChecked0.symm bfs0 scores0 margin0

private theorem key0 : MostafaFinal.ScoresOn 5 [[32, 288, 560, 832, 834, 1091]] :=
  MostafaFinal.scoresOn_singleton_of_serial code0 [32, 288, 560, 832, 834, 1091] (Eq.refl [32, 288, 560, 832, 834, 1091]) (by decide) (by decide +kernel) checked0


private def code1 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 4].get, #v[2, 2, 3, 4, 4, 4].get, #v[0, 0, 0, 1, 1, 3].get⟩
private def adj1 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 5, 6], [5, 6, 7, 9], [3, 4], [3, 4], [4, 8], [7, 9], [4, 8]]
private def witness1 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(4, 2), (4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 4), (6, 4), (5, 4), (4, 4), (2, 2), (3, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled1 : Vector Nat 10 := #v[0, 0, 60, 74, 76, 32, 32, 14, 2, 14]
private theorem bfs1 : bfsCheck 10 (adjData adj1) (witnessData witness1) = true := Eq.refl true
private theorem scores1 : scoresCheck 10 4 (witnessData witness1) scaled1.toList = true := Eq.refl true
private theorem margin1 : marginCheck 10 (adjData adj1) scaled1.toList = true := Eq.refl true
private def vertices1 : Vector code1.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code1.extra 5))⟩]
private def edges1 : List (code1.Vertex × code1.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code1.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code1.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code1.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inl 4)]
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

private theorem key1 : MostafaFinal.ScoresOn 5 [[32, 288, 560, 833, 833, 1091]] :=
  MostafaFinal.scoresOn_singleton_of_serial code1 [32, 288, 560, 833, 833, 1091] (Eq.refl [32, 288, 560, 833, 833, 1091]) (by decide) (by decide +kernel) checked1

def keys : List (List ℕ) := [[32, 288, 560, 832, 834, 1091],
  [32, 288, 560, 833, 833, 1091]]

theorem all_strict : MostafaFinal.ScoresOn 5 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key0, key1⟩

end Orbit5At0N2
