/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At2N8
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
namespace Orbit5At2N8

private def code2 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 0, 0, 2, 3].get⟩
private def adj2 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 4], [4, 5, 7], [2, 3, 6, 9], [3, 6], [4, 5], [3, 8], [7, 9], [4, 8]]
private def witness2 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 2), (4, 2), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled2 : Vector Nat 10 := #v[0, 0, 30, 19, 46, 2, 5, 4, 2, 10]
private theorem bfs2 : bfsCheck 10 (adjData adj2) (witnessData witness2) = true := Eq.refl true
private theorem scores2 : scoresCheck 10 2 (witnessData witness2) scaled2.toList = true := Eq.refl true
private theorem margin2 : marginCheck 10 (adjData adj2) scaled2.toList = true := Eq.refl true
private def vertices2 : Vector code2.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code2.extra 5))⟩]
private def edges2 : List (code2.Vertex × code2.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code2.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code2.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code2.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inl 4)]
private theorem increasing2 : MostafaCompact.increasing (vertices2.toList.map (vertexKey code2)) = true := Eq.refl true
private theorem verticesChecked2 : (letI := codeOrder code2; vertexVector code2.Vertex) = vertices2 :=
  vertexVector_of_increasing code2 vertices2 increasing2
private theorem edgesChecked2 : ((orderedEdges code2) == edges2) = true := Eq.refl true
private theorem adjRaw2 : ((predecessorsFrom code2 vertices2 edges2).toList == adj2.toList) = true := Eq.refl true
private theorem adjChecked2 : (letI := codeOrder code2; indexedPredecessors code2.graph) = adj2 := by
  rw [← predecessorsFrom_eq, verticesChecked2, beq_iff_eq.mp edgesChecked2]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw2)
private theorem checked2 :
    4 * codeD code2 < (Fintype.card code2.Vertex - 6) * codeC code2 :=
  MostafaFinal.strict_of_compact code2 adj2 witness2 scaled2 2
    adjChecked2.symm bfs2 scores2 margin2

private theorem key2 : MostafaFinal.ScoresOn 5 [[32, 288, 576, 832, 834, 835]] :=
  MostafaFinal.scoresOn_singleton_of_serial code2 [32, 288, 576, 832, 834, 835] (Eq.refl [32, 288, 576, 832, 834, 835]) (by decide) (by decide +kernel) checked2


private def code3 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 0, 1, 1, 3].get⟩
private def adj3 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 4], [5, 6, 7], [2, 5, 6, 9], [3, 4], [3, 4], [3, 8], [7, 9], [4, 8]]
private def witness3 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(1, 1), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 2), (4, 2), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 3), (5, 3), (4, 3), (1, 1), (3, 3), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled3 : Vector Nat 10 := #v[0, 0, 90, 37, 133, 22, 22, 14, 16, 38]
private theorem bfs3 : bfsCheck 10 (adjData adj3) (witnessData witness3) = true := Eq.refl true
private theorem scores3 : scoresCheck 10 6 (witnessData witness3) scaled3.toList = true := Eq.refl true
private theorem margin3 : marginCheck 10 (adjData adj3) scaled3.toList = true := Eq.refl true
private def vertices3 : Vector code3.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code3.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code3.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code3.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code3.extra 5))⟩]
private def edges3 : List (code3.Vertex × code3.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code3.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code3.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code3.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code3.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code3.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code3.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code3.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code3.extra 5))⟩, Sum.inl 4)]
private theorem increasing3 : MostafaCompact.increasing (vertices3.toList.map (vertexKey code3)) = true := Eq.refl true
private theorem verticesChecked3 : (letI := codeOrder code3; vertexVector code3.Vertex) = vertices3 :=
  vertexVector_of_increasing code3 vertices3 increasing3
private theorem edgesChecked3 : ((orderedEdges code3) == edges3) = true := Eq.refl true
private theorem adjRaw3 : ((predecessorsFrom code3 vertices3 edges3).toList == adj3.toList) = true := Eq.refl true
private theorem adjChecked3 : (letI := codeOrder code3; indexedPredecessors code3.graph) = adj3 := by
  rw [← predecessorsFrom_eq, verticesChecked3, beq_iff_eq.mp edgesChecked3]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw3)
private theorem checked3 :
    4 * codeD code3 < (Fintype.card code3.Vertex - 6) * codeC code3 :=
  MostafaFinal.strict_of_compact code3 adj3 witness3 scaled3 6
    adjChecked3.symm bfs3 scores3 margin3

private theorem key3 : MostafaFinal.ScoresOn 5 [[32, 288, 576, 833, 833, 835]] :=
  MostafaFinal.scoresOn_singleton_of_serial code3 [32, 288, 576, 833, 833, 835] (Eq.refl [32, 288, 576, 833, 833, 835]) (by decide) (by decide +kernel) checked3


private def code4 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 0, 1, 2, 2].get⟩
private def adj4 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 4], [5, 6, 8], [2, 5, 7, 9], [3, 4], [3, 7], [4, 6], [3, 9], [4, 8]]
private def witness4 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled4 : Vector Nat 10 := #v[0, 0, 30, 8, 44, 8, 3, 9, 3, 9]
private theorem bfs4 : bfsCheck 10 (adjData adj4) (witnessData witness4) = true := Eq.refl true
private theorem scores4 : scoresCheck 10 2 (witnessData witness4) scaled4.toList = true := Eq.refl true
private theorem margin4 : marginCheck 10 (adjData adj4) scaled4.toList = true := Eq.refl true
private def vertices4 : Vector code4.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code4.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code4.extra 5))⟩]
private def edges4 : List (code4.Vertex × code4.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code4.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code4.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code4.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code4.extra 5))⟩, Sum.inl 4)]
private theorem increasing4 : MostafaCompact.increasing (vertices4.toList.map (vertexKey code4)) = true := Eq.refl true
private theorem verticesChecked4 : (letI := codeOrder code4; vertexVector code4.Vertex) = vertices4 :=
  vertexVector_of_increasing code4 vertices4 increasing4
private theorem edgesChecked4 : ((orderedEdges code4) == edges4) = true := Eq.refl true
private theorem adjRaw4 : ((predecessorsFrom code4 vertices4 edges4).toList == adj4.toList) = true := Eq.refl true
private theorem adjChecked4 : (letI := codeOrder code4; indexedPredecessors code4.graph) = adj4 := by
  rw [← predecessorsFrom_eq, verticesChecked4, beq_iff_eq.mp edgesChecked4]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw4)
private theorem checked4 :
    4 * codeD code4 < (Fintype.card code4.Vertex - 6) * codeC code4 :=
  MostafaFinal.strict_of_compact code4 adj4 witness4 scaled4 2
    adjChecked4.symm bfs4 scores4 margin4

private theorem key4 : MostafaFinal.ScoresOn 5 [[32, 288, 576, 833, 834, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code4 [32, 288, 576, 833, 834, 834] (Eq.refl [32, 288, 576, 833, 834, 834]) (by decide) (by decide +kernel) checked4


private def code5 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 1, 0, 2, 2].get⟩
private def adj5 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 5], [4, 6, 8], [3, 5, 7, 9], [2, 4], [3, 7], [4, 6], [3, 9], [4, 8]]
private def witness5 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(5, 2), (5, 2), (4, 2), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (3, 3)], #v[(4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(5, 2), (5, 2), (4, 2), (1, 1), (2, 2), (3, 2), (2, 1), (3, 3), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (3, 3), (2, 1), (1, 1), (0, 1)]]
private def scaled5 : Vector Nat 10 := #v[0, 0, 90, 44, 140, 108, 5, 17, 5, 17]
private theorem bfs5 : bfsCheck 10 (adjData adj5) (witnessData witness5) = true := Eq.refl true
private theorem scores5 : scoresCheck 10 6 (witnessData witness5) scaled5.toList = true := Eq.refl true
private theorem margin5 : marginCheck 10 (adjData adj5) scaled5.toList = true := Eq.refl true
private def vertices5 : Vector code5.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code5.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code5.extra 5))⟩]
private def edges5 : List (code5.Vertex × code5.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code5.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code5.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code5.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code5.extra 5))⟩, Sum.inl 4)]
private theorem increasing5 : MostafaCompact.increasing (vertices5.toList.map (vertexKey code5)) = true := Eq.refl true
private theorem verticesChecked5 : (letI := codeOrder code5; vertexVector code5.Vertex) = vertices5 :=
  vertexVector_of_increasing code5 vertices5 increasing5
private theorem edgesChecked5 : ((orderedEdges code5) == edges5) = true := Eq.refl true
private theorem adjRaw5 : ((predecessorsFrom code5 vertices5 edges5).toList == adj5.toList) = true := Eq.refl true
private theorem adjChecked5 : (letI := codeOrder code5; indexedPredecessors code5.graph) = adj5 := by
  rw [← predecessorsFrom_eq, verticesChecked5, beq_iff_eq.mp edgesChecked5]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw5)
private theorem checked5 :
    4 * codeD code5 < (Fintype.card code5.Vertex - 6) * codeC code5 :=
  MostafaFinal.strict_of_compact code5 adj5 witness5 scaled5 6
    adjChecked5.symm bfs5 scores5 margin5

private theorem key5 : MostafaFinal.ScoresOn 5 [[32, 288, 577, 832, 834, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code5 [32, 288, 577, 832, 834, 834] (Eq.refl [32, 288, 577, 832, 834, 834]) (by decide) (by decide +kernel) checked5


private def code6 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 1, 1, 1, 2].get⟩
private def adj6 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 5], [6, 7, 8], [5, 6, 7, 9], [2, 4], [3, 4], [3, 4], [3, 9], [4, 8]]
private def witness6 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(2, 1), (0, 1), (1, 1), (5, 2), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 2), (5, 2), (4, 2), (0, 1), (2, 2), (3, 2), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled6 : Vector Nat 10 := #v[0, 0, 30, 5, 45, 36, 5, 5, 2, 10]
private theorem bfs6 : bfsCheck 10 (adjData adj6) (witnessData witness6) = true := Eq.refl true
private theorem scores6 : scoresCheck 10 2 (witnessData witness6) scaled6.toList = true := Eq.refl true
private theorem margin6 : marginCheck 10 (adjData adj6) scaled6.toList = true := Eq.refl true
private def vertices6 : Vector code6.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code6.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code6.extra 5))⟩]
private def edges6 : List (code6.Vertex × code6.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code6.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code6.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code6.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code6.extra 5))⟩, Sum.inl 4)]
private theorem increasing6 : MostafaCompact.increasing (vertices6.toList.map (vertexKey code6)) = true := Eq.refl true
private theorem verticesChecked6 : (letI := codeOrder code6; vertexVector code6.Vertex) = vertices6 :=
  vertexVector_of_increasing code6 vertices6 increasing6
private theorem edgesChecked6 : ((orderedEdges code6) == edges6) = true := Eq.refl true
private theorem adjRaw6 : ((predecessorsFrom code6 vertices6 edges6).toList == adj6.toList) = true := Eq.refl true
private theorem adjChecked6 : (letI := codeOrder code6; indexedPredecessors code6.graph) = adj6 := by
  rw [← predecessorsFrom_eq, verticesChecked6, beq_iff_eq.mp edgesChecked6]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw6)
private theorem checked6 :
    4 * codeD code6 < (Fintype.card code6.Vertex - 6) * codeC code6 :=
  MostafaFinal.strict_of_compact code6 adj6 witness6 scaled6 2
    adjChecked6.symm bfs6 scores6 margin6

private theorem key6 : MostafaFinal.ScoresOn 5 [[32, 288, 577, 833, 833, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code6 [32, 288, 577, 833, 833, 834] (Eq.refl [32, 288, 577, 833, 833, 834]) (by decide) (by decide +kernel) checked6


private def code7 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 2, 1, 1, 1].get⟩
private def adj7 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 5], [7, 8, 9], [6, 7, 8, 9], [2, 6], [4, 5], [3, 4], [3, 4], [3, 4]]
private def witness7 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (6, 3), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (6, 3), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (5, 3), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1)], #v[(6, 3), (6, 3), (5, 3), (0, 1), (2, 3), (4, 3), (3, 3), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 3), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (4, 3), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (2, 2), (0, 1)]]
private def scaled7 : Vector Nat 10 := #v[0, 0, 90, 9, 129, 108, 120, 12, 12, 12]
private theorem bfs7 : bfsCheck 10 (adjData adj7) (witnessData witness7) = true := Eq.refl true
private theorem scores7 : scoresCheck 10 6 (witnessData witness7) scaled7.toList = true := Eq.refl true
private theorem margin7 : marginCheck 10 (adjData adj7) scaled7.toList = true := Eq.refl true
private def vertices7 : Vector code7.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code7.extra 5))⟩]
private def edges7 : List (code7.Vertex × code7.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code7.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code7.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code7.extra 5))⟩, Sum.inl 4)]
private theorem increasing7 : MostafaCompact.increasing (vertices7.toList.map (vertexKey code7)) = true := Eq.refl true
private theorem verticesChecked7 : (letI := codeOrder code7; vertexVector code7.Vertex) = vertices7 :=
  vertexVector_of_increasing code7 vertices7 increasing7
private theorem edgesChecked7 : ((orderedEdges code7) == edges7) = true := Eq.refl true
private theorem adjRaw7 : ((predecessorsFrom code7 vertices7 edges7).toList == adj7.toList) = true := Eq.refl true
private theorem adjChecked7 : (letI := codeOrder code7; indexedPredecessors code7.graph) = adj7 := by
  rw [← predecessorsFrom_eq, verticesChecked7, beq_iff_eq.mp edgesChecked7]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw7)
private theorem checked7 :
    4 * codeD code7 < (Fintype.card code7.Vertex - 6) * codeC code7 :=
  MostafaFinal.strict_of_compact code7 adj7 witness7 scaled7 6
    adjChecked7.symm bfs7 scores7 margin7

private theorem key7 : MostafaFinal.ScoresOn 5 [[32, 288, 578, 833, 833, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code7 [32, 288, 578, 833, 833, 833] (Eq.refl [32, 288, 578, 833, 833, 833]) (by decide) (by decide +kernel) checked7


private def code8 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 1, 0, 0, 2, 2].get⟩
private def adj8 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 5], [1, 2], [5, 6, 8], [2, 4, 7, 9], [4, 7], [5, 6], [4, 9], [5, 8]]
private def witness8 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 2), (1, 1)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 3)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 2), (2, 1), (3, 3), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (3, 3), (2, 1), (1, 1), (0, 1)]]
private def scaled8 : Vector Nat 10 := #v[0, 0, 120, 48, 44, 140, 5, 17, 5, 17]
private theorem bfs8 : bfsCheck 10 (adjData adj8) (witnessData witness8) = true := Eq.refl true
private theorem scores8 : scoresCheck 10 6 (witnessData witness8) scaled8.toList = true := Eq.refl true
private theorem margin8 : marginCheck 10 (adjData adj8) scaled8.toList = true := Eq.refl true
private def vertices8 : Vector code8.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code8.extra 5))⟩]
private def edges8 : List (code8.Vertex × code8.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code8.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code8.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code8.extra 5))⟩, Sum.inl 4)]
private theorem increasing8 : MostafaCompact.increasing (vertices8.toList.map (vertexKey code8)) = true := Eq.refl true
private theorem verticesChecked8 : (letI := codeOrder code8; vertexVector code8.Vertex) = vertices8 :=
  vertexVector_of_increasing code8 vertices8 increasing8
private theorem edgesChecked8 : ((orderedEdges code8) == edges8) = true := Eq.refl true
private theorem adjRaw8 : ((predecessorsFrom code8 vertices8 edges8).toList == adj8.toList) = true := Eq.refl true
private theorem adjChecked8 : (letI := codeOrder code8; indexedPredecessors code8.graph) = adj8 := by
  rw [← predecessorsFrom_eq, verticesChecked8, beq_iff_eq.mp edgesChecked8]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw8)
private theorem checked8 :
    4 * codeD code8 < (Fintype.card code8.Vertex - 6) * codeC code8 :=
  MostafaFinal.strict_of_compact code8 adj8 witness8 scaled8 6
    adjChecked8.symm bfs8 scores8 margin8

private theorem key8 : MostafaFinal.ScoresOn 5 [[32, 289, 576, 832, 834, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code8 [32, 289, 576, 832, 834, 834] (Eq.refl [32, 289, 576, 832, 834, 834]) (by decide) (by decide +kernel) checked8


private def code9 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 1, 0, 1, 1, 2].get⟩
private def adj9 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 5], [1, 2], [6, 7, 8], [2, 6, 7, 9], [4, 5], [4, 5], [4, 9], [5, 8]]
private def witness9 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled9 : Vector Nat 10 := #v[0, 0, 40, 16, 5, 45, 5, 5, 2, 10]
private theorem bfs9 : bfsCheck 10 (adjData adj9) (witnessData witness9) = true := Eq.refl true
private theorem scores9 : scoresCheck 10 2 (witnessData witness9) scaled9.toList = true := Eq.refl true
private theorem margin9 : marginCheck 10 (adjData adj9) scaled9.toList = true := Eq.refl true
private def vertices9 : Vector code9.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code9.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code9.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code9.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code9.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code9.extra 5))⟩]
private def edges9 : List (code9.Vertex × code9.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code9.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code9.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code9.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code9.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code9.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code9.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code9.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code9.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code9.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code9.extra 5))⟩, Sum.inl 4)]
private theorem increasing9 : MostafaCompact.increasing (vertices9.toList.map (vertexKey code9)) = true := Eq.refl true
private theorem verticesChecked9 : (letI := codeOrder code9; vertexVector code9.Vertex) = vertices9 :=
  vertexVector_of_increasing code9 vertices9 increasing9
private theorem edgesChecked9 : ((orderedEdges code9) == edges9) = true := Eq.refl true
private theorem adjRaw9 : ((predecessorsFrom code9 vertices9 edges9).toList == adj9.toList) = true := Eq.refl true
private theorem adjChecked9 : (letI := codeOrder code9; indexedPredecessors code9.graph) = adj9 := by
  rw [← predecessorsFrom_eq, verticesChecked9, beq_iff_eq.mp edgesChecked9]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw9)
private theorem checked9 :
    4 * codeD code9 < (Fintype.card code9.Vertex - 6) * codeC code9 :=
  MostafaFinal.strict_of_compact code9 adj9 witness9 scaled9 2
    adjChecked9.symm bfs9 scores9 margin9

private theorem key9 : MostafaFinal.ScoresOn 5 [[32, 289, 576, 833, 833, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code9 [32, 289, 576, 833, 833, 834] (Eq.refl [32, 289, 576, 833, 833, 834]) (by decide) (by decide +kernel) checked9

def keys : List (List ℕ) := [[32, 288, 576, 832, 834, 835],
  [32, 288, 576, 833, 833, 835],
  [32, 288, 576, 833, 834, 834],
  [32, 288, 577, 832, 834, 834],
  [32, 288, 577, 833, 833, 834],
  [32, 288, 578, 833, 833, 833],
  [32, 289, 576, 832, 834, 834],
  [32, 289, 576, 833, 833, 834]]

theorem all_strict : MostafaFinal.ScoresOn 5 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key2, MostafaFinal.scoresOn_append.mpr
        ⟨key3, MostafaFinal.scoresOn_append.mpr
          ⟨key4, MostafaFinal.scoresOn_append.mpr
            ⟨key5, MostafaFinal.scoresOn_append.mpr
              ⟨key6, MostafaFinal.scoresOn_append.mpr
                ⟨key7, MostafaFinal.scoresOn_append.mpr
                  ⟨key8, key9⟩⟩⟩⟩⟩⟩⟩

end Orbit5At2N8
