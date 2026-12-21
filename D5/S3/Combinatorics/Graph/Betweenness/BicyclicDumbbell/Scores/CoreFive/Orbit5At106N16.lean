/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At106N16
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
namespace Orbit5At106N16

private def code106 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 1, 0, 1, 1].get⟩
private def adj106 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 6, 7], [7, 8, 9], [2, 4, 8, 9], [4, 5], [5, 6], [5, 6]]
private def witness106 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled106 : Vector Nat 10 := #v[0, 16, 0, 28, 40, 5, 33, 8, 2, 2]
private theorem bfs106 : bfsCheck 10 (adjData adj106) (witnessData witness106) = true := Eq.refl true
private theorem scores106 : scoresCheck 10 2 (witnessData witness106) scaled106.toList = true := Eq.refl true
private theorem margin106 : marginCheck 10 (adjData adj106) scaled106.toList = true := Eq.refl true
private def vertices106 : Vector code106.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code106.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code106.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code106.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩]
private def edges106 : List (code106.Vertex × code106.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code106.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code106.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code106.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code106.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code106.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code106.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code106.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩, Sum.inl 4)]
private theorem increasing106 : MostafaCompact.increasing (vertices106.toList.map (vertexKey code106)) = true := Eq.refl true
private theorem verticesChecked106 : (letI := codeOrder code106; vertexVector code106.Vertex) = vertices106 :=
  vertexVector_of_increasing code106 vertices106 increasing106
private theorem edgesChecked106 : ((orderedEdges code106) == edges106) = true := Eq.refl true
private theorem adjRaw106 : ((predecessorsFrom code106 vertices106 edges106).toList == adj106.toList) = true := Eq.refl true
private theorem adjChecked106 : (letI := codeOrder code106; indexedPredecessors code106.graph) = adj106 := by
  rw [← predecessorsFrom_eq, verticesChecked106, beq_iff_eq.mp edgesChecked106]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw106)
private theorem checked106 :
    4 * codeD code106 < (Fintype.card code106.Vertex - 6) * codeC code106 :=
  MostafaFinal.strict_of_compact code106 adj106 witness106 scaled106 2
    adjChecked106.symm bfs106 scores106 margin106

private theorem key106 : MostafaFinal.ScoresOn 5 [[34, 320, 561, 576, 833, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code106 [34, 320, 561, 576, 833, 833] (Eq.refl [34, 320, 561, 576, 833, 833]) (by decide) (by decide +kernel) checked106


private def code107 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 1, 0, 0, 0, 2].get⟩
private def adj107 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4], [3, 6, 7], [2, 7], [4, 7, 8], [4, 5, 6, 9], [6, 9], [7, 8]]
private def witness107 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1)]]
private def scaled107 : Vector Nat 10 := #v[0, 16, 0, 28, 36, 16, 11, 37, 1, 3]
private theorem bfs107 : bfsCheck 10 (adjData adj107) (witnessData witness107) = true := Eq.refl true
private theorem scores107 : scoresCheck 10 2 (witnessData witness107) scaled107.toList = true := Eq.refl true
private theorem margin107 : marginCheck 10 (adjData adj107) scaled107.toList = true := Eq.refl true
private def vertices107 : Vector code107.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code107.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code107.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code107.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code107.extra 5))⟩]
private def edges107 : List (code107.Vertex × code107.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code107.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code107.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code107.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code107.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code107.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code107.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code107.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code107.extra 5))⟩, Sum.inl 4)]
private theorem increasing107 : MostafaCompact.increasing (vertices107.toList.map (vertexKey code107)) = true := Eq.refl true
private theorem verticesChecked107 : (letI := codeOrder code107; vertexVector code107.Vertex) = vertices107 :=
  vertexVector_of_increasing code107 vertices107 increasing107
private theorem edgesChecked107 : ((orderedEdges code107) == edges107) = true := Eq.refl true
private theorem adjRaw107 : ((predecessorsFrom code107 vertices107 edges107).toList == adj107.toList) = true := Eq.refl true
private theorem adjChecked107 : (letI := codeOrder code107; indexedPredecessors code107.graph) = adj107 := by
  rw [← predecessorsFrom_eq, verticesChecked107, beq_iff_eq.mp edgesChecked107]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw107)
private theorem checked107 :
    4 * codeD code107 < (Fintype.card code107.Vertex - 6) * codeC code107 :=
  MostafaFinal.strict_of_compact code107 adj107 witness107 scaled107 2
    adjChecked107.symm bfs107 scores107 margin107

private theorem key107 : MostafaFinal.ScoresOn 5 [[34, 321, 560, 576, 832, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code107 [34, 321, 560, 576, 832, 834] (Eq.refl [34, 321, 560, 576, 832, 834]) (by decide) (by decide +kernel) checked107


private def code108 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 1, 0, 0, 1, 1].get⟩
private def adj108 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4], [3, 6, 7], [2, 7], [4, 8, 9], [4, 5, 8, 9], [6, 7], [6, 7]]
private def witness108 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 2), (5, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (4, 3), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 2)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 3), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (1, 1), (3, 3), (0, 1), (2, 3), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 3), (0, 1), (1, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 2), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 1), (3, 2), (2, 2), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1)]]
private def scaled108 : Vector Nat 10 := #v[0, 48, 0, 84, 114, 48, 27, 111, 6, 6]
private theorem bfs108 : bfsCheck 10 (adjData adj108) (witnessData witness108) = true := Eq.refl true
private theorem scores108 : scoresCheck 10 6 (witnessData witness108) scaled108.toList = true := Eq.refl true
private theorem margin108 : marginCheck 10 (adjData adj108) scaled108.toList = true := Eq.refl true
private def vertices108 : Vector code108.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code108.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code108.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code108.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code108.extra 5))⟩]
private def edges108 : List (code108.Vertex × code108.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code108.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code108.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code108.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code108.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code108.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code108.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code108.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code108.extra 5))⟩, Sum.inl 4)]
private theorem increasing108 : MostafaCompact.increasing (vertices108.toList.map (vertexKey code108)) = true := Eq.refl true
private theorem verticesChecked108 : (letI := codeOrder code108; vertexVector code108.Vertex) = vertices108 :=
  vertexVector_of_increasing code108 vertices108 increasing108
private theorem edgesChecked108 : ((orderedEdges code108) == edges108) = true := Eq.refl true
private theorem adjRaw108 : ((predecessorsFrom code108 vertices108 edges108).toList == adj108.toList) = true := Eq.refl true
private theorem adjChecked108 : (letI := codeOrder code108; indexedPredecessors code108.graph) = adj108 := by
  rw [← predecessorsFrom_eq, verticesChecked108, beq_iff_eq.mp edgesChecked108]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw108)
private theorem checked108 :
    4 * codeD code108 < (Fintype.card code108.Vertex - 6) * codeC code108 :=
  MostafaFinal.strict_of_compact code108 adj108 witness108 scaled108 6
    adjChecked108.symm bfs108 scores108 margin108

private theorem key108 : MostafaFinal.ScoresOn 5 [[34, 321, 560, 576, 833, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code108 [34, 321, 560, 576, 833, 833] (Eq.refl [34, 321, 560, 576, 833, 833]) (by decide) (by decide +kernel) checked108


private def code109 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[3, 0, 0, 0, 0, 2].get⟩
private def adj109 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 7], [5, 6, 7], [4, 6, 8], [2, 4, 5, 9], [3, 4], [5, 9], [6, 8]]
private def witness109 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (3, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 2), (4, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1)]]
private def scaled109 : Vector Nat 10 := #v[0, 16, 0, 28, 40, 12, 27, 36, 1, 2]
private theorem bfs109 : bfsCheck 10 (adjData adj109) (witnessData witness109) = true := Eq.refl true
private theorem scores109 : scoresCheck 10 2 (witnessData witness109) scaled109.toList = true := Eq.refl true
private theorem margin109 : marginCheck 10 (adjData adj109) scaled109.toList = true := Eq.refl true
private def vertices109 : Vector code109.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code109.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code109.extra 5))⟩]
private def edges109 : List (code109.Vertex × code109.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code109.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code109.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code109.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code109.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code109.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code109.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code109.extra 5))⟩, Sum.inl 4)]
private theorem increasing109 : MostafaCompact.increasing (vertices109.toList.map (vertexKey code109)) = true := Eq.refl true
private theorem verticesChecked109 : (letI := codeOrder code109; vertexVector code109.Vertex) = vertices109 :=
  vertexVector_of_increasing code109 vertices109 increasing109
private theorem edgesChecked109 : ((orderedEdges code109) == edges109) = true := Eq.refl true
private theorem adjRaw109 : ((predecessorsFrom code109 vertices109 edges109).toList == adj109.toList) = true := Eq.refl true
private theorem adjChecked109 : (letI := codeOrder code109; indexedPredecessors code109.graph) = adj109 := by
  rw [← predecessorsFrom_eq, verticesChecked109, beq_iff_eq.mp edgesChecked109]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw109)
private theorem checked109 :
    4 * codeD code109 < (Fintype.card code109.Vertex - 6) * codeC code109 :=
  MostafaFinal.strict_of_compact code109 adj109 witness109 scaled109 2
    adjChecked109.symm bfs109 scores109 margin109

private theorem key109 : MostafaFinal.ScoresOn 5 [[35, 320, 560, 576, 832, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code109 [35, 320, 560, 576, 832, 834] (Eq.refl [35, 320, 560, 576, 832, 834]) (by decide) (by decide +kernel) checked109


private def code110 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[3, 0, 0, 0, 1, 1].get⟩
private def adj110 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 7], [5, 6, 7], [4, 8, 9], [2, 4, 8, 9], [3, 4], [5, 6], [5, 6]]
private def witness110 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 3), (1, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(5, 1), (4, 1), (3, 3), (3, 1), (1, 1), (0, 1), (2, 3), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 3), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (2, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (2, 2), (1, 1), (1, 1), (3, 2), (2, 2), (0, 1)]]
private def scaled110 : Vector Nat 10 := #v[0, 48, 0, 84, 124, 33, 81, 108, 4, 4]
private theorem bfs110 : bfsCheck 10 (adjData adj110) (witnessData witness110) = true := Eq.refl true
private theorem scores110 : scoresCheck 10 6 (witnessData witness110) scaled110.toList = true := Eq.refl true
private theorem margin110 : marginCheck 10 (adjData adj110) scaled110.toList = true := Eq.refl true
private def vertices110 : Vector code110.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code110.extra 5))⟩]
private def edges110 : List (code110.Vertex × code110.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code110.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code110.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code110.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code110.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code110.extra 5))⟩, Sum.inl 4)]
private theorem increasing110 : MostafaCompact.increasing (vertices110.toList.map (vertexKey code110)) = true := Eq.refl true
private theorem verticesChecked110 : (letI := codeOrder code110; vertexVector code110.Vertex) = vertices110 :=
  vertexVector_of_increasing code110 vertices110 increasing110
private theorem edgesChecked110 : ((orderedEdges code110) == edges110) = true := Eq.refl true
private theorem adjRaw110 : ((predecessorsFrom code110 vertices110 edges110).toList == adj110.toList) = true := Eq.refl true
private theorem adjChecked110 : (letI := codeOrder code110; indexedPredecessors code110.graph) = adj110 := by
  rw [← predecessorsFrom_eq, verticesChecked110, beq_iff_eq.mp edgesChecked110]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw110)
private theorem checked110 :
    4 * codeD code110 < (Fintype.card code110.Vertex - 6) * codeC code110 :=
  MostafaFinal.strict_of_compact code110 adj110 witness110 scaled110 6
    adjChecked110.symm bfs110 scores110 margin110

private theorem key110 : MostafaFinal.ScoresOn 5 [[35, 320, 560, 576, 833, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code110 [35, 320, 560, 576, 833, 833] (Eq.refl [35, 320, 560, 576, 833, 833]) (by decide) (by decide +kernel) checked110


private def code111 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 4, 4, 3, 4].get, #v[0, 0, 0, 2, 3, 0].get⟩
private def adj111 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 4, 5], [4, 7, 9], [1, 2, 3, 6], [2, 6], [4, 5], [3, 8], [7, 9], [3, 8]]
private def witness111 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(3, 2), (2, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (4, 2), (2, 2), (3, 2), (5, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled111 : Vector Nat 10 := #v[0, 0, 44, 74, 100, 4, 12, 14, 2, 14]
private theorem bfs111 : bfsCheck 10 (adjData adj111) (witnessData witness111) = true := Eq.refl true
private theorem scores111 : scoresCheck 10 4 (witnessData witness111) scaled111.toList = true := Eq.refl true
private theorem margin111 : marginCheck 10 (adjData adj111) scaled111.toList = true := Eq.refl true
private def vertices111 : Vector code111.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩]
private def edges111 : List (code111.Vertex × code111.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4)]
private theorem increasing111 : MostafaCompact.increasing (vertices111.toList.map (vertexKey code111)) = true := Eq.refl true
private theorem verticesChecked111 : (letI := codeOrder code111; vertexVector code111.Vertex) = vertices111 :=
  vertexVector_of_increasing code111 vertices111 increasing111
private theorem edgesChecked111 : ((orderedEdges code111) == edges111) = true := Eq.refl true
private theorem adjRaw111 : ((predecessorsFrom code111 vertices111 edges111).toList == adj111.toList) = true := Eq.refl true
private theorem adjChecked111 : (letI := codeOrder code111; indexedPredecessors code111.graph) = adj111 := by
  rw [← predecessorsFrom_eq, verticesChecked111, beq_iff_eq.mp edgesChecked111]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw111)
private theorem checked111 :
    4 * codeD code111 < (Fintype.card code111.Vertex - 6) * codeC code111 :=
  MostafaFinal.strict_of_compact code111 adj111 witness111 scaled111 4
    adjChecked111.symm bfs111 scores111 margin111

private theorem key111 : MostafaFinal.ScoresOn 5 [[32, 320, 576, 578, 819, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code111 [32, 320, 576, 578, 819, 832] (Eq.refl [32, 320, 576, 578, 819, 832]) (by decide) (by decide +kernel) checked111


private def code112 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 4, 4, 3, 4].get, #v[0, 0, 1, 1, 3, 0].get⟩
private def adj112 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 5, 6], [4, 7, 9], [1, 3, 5, 6], [2, 4], [2, 4], [3, 8], [7, 9], [3, 8]]
private def witness112 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 2), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (3, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 2), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 2), (1, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 4), (4, 2), (5, 4), (2, 2), (3, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled112 : Vector Nat 10 := #v[0, 0, 34, 74, 98, 24, 24, 14, 2, 14]
private theorem bfs112 : bfsCheck 10 (adjData adj112) (witnessData witness112) = true := Eq.refl true
private theorem scores112 : scoresCheck 10 4 (witnessData witness112) scaled112.toList = true := Eq.refl true
private theorem margin112 : marginCheck 10 (adjData adj112) scaled112.toList = true := Eq.refl true
private def vertices112 : Vector code112.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩]
private def edges112 : List (code112.Vertex × code112.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4)]
private theorem increasing112 : MostafaCompact.increasing (vertices112.toList.map (vertexKey code112)) = true := Eq.refl true
private theorem verticesChecked112 : (letI := codeOrder code112; vertexVector code112.Vertex) = vertices112 :=
  vertexVector_of_increasing code112 vertices112 increasing112
private theorem edgesChecked112 : ((orderedEdges code112) == edges112) = true := Eq.refl true
private theorem adjRaw112 : ((predecessorsFrom code112 vertices112 edges112).toList == adj112.toList) = true := Eq.refl true
private theorem adjChecked112 : (letI := codeOrder code112; indexedPredecessors code112.graph) = adj112 := by
  rw [← predecessorsFrom_eq, verticesChecked112, beq_iff_eq.mp edgesChecked112]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw112)
private theorem checked112 :
    4 * codeD code112 < (Fintype.card code112.Vertex - 6) * codeC code112 :=
  MostafaFinal.strict_of_compact code112 adj112 witness112 scaled112 4
    adjChecked112.symm bfs112 scores112 margin112

private theorem key112 : MostafaFinal.ScoresOn 5 [[32, 320, 577, 577, 819, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code112 [32, 320, 577, 577, 819, 832] (Eq.refl [32, 320, 577, 577, 819, 832]) (by decide) (by decide +kernel) checked112


private def code113 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[4, 4, 2, 3, 4, 4].get, #v[0, 0, 3, 0, 0, 2].get⟩
private def adj113 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 5, 7], [2, 4, 8], [0, 1, 3, 9], [2, 6], [5, 7], [2, 6], [3, 9], [4, 8]]
private def witness113 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 2), (2, 1)], #v[(2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(1, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 2), (1, 1)], #v[(4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 2)], #v[(5, 2), (5, 2), (2, 2), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 4)], #v[(4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 2)], #v[(3, 2), (3, 2), (2, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (3, 2), (2, 2), (1, 1), (4, 2), (5, 4), (4, 2), (1, 1), (0, 1)]]
private def scaled113 : Vector Nat 10 := #v[0, 0, 74, 86, 70, 14, 2, 14, 10, 6]
private theorem bfs113 : bfsCheck 10 (adjData adj113) (witnessData witness113) = true := Eq.refl true
private theorem scores113 : scoresCheck 10 4 (witnessData witness113) scaled113.toList = true := Eq.refl true
private theorem margin113 : marginCheck 10 (adjData adj113) scaled113.toList = true := Eq.refl true
private def vertices113 : Vector code113.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code113.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code113.extra 5))⟩]
private def edges113 : List (code113.Vertex × code113.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code113.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code113.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code113.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code113.extra 5))⟩, Sum.inl 4)]
private theorem increasing113 : MostafaCompact.increasing (vertices113.toList.map (vertexKey code113)) = true := Eq.refl true
private theorem verticesChecked113 : (letI := codeOrder code113; vertexVector code113.Vertex) = vertices113 :=
  vertexVector_of_increasing code113 vertices113 increasing113
private theorem edgesChecked113 : ((orderedEdges code113) == edges113) = true := Eq.refl true
private theorem adjRaw113 : ((predecessorsFrom code113 vertices113 edges113).toList == adj113.toList) = true := Eq.refl true
private theorem adjChecked113 : (letI := codeOrder code113; indexedPredecessors code113.graph) = adj113 := by
  rw [← predecessorsFrom_eq, verticesChecked113, beq_iff_eq.mp edgesChecked113]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw113)
private theorem checked113 :
    4 * codeD code113 < (Fintype.card code113.Vertex - 6) * codeC code113 :=
  MostafaFinal.strict_of_compact code113 adj113 witness113 scaled113 4
    adjChecked113.symm bfs113 scores113 margin113

private theorem key113 : MostafaFinal.ScoresOn 5 [[64, 320, 547, 560, 832, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code113 [64, 320, 547, 560, 832, 834] (Eq.refl [64, 320, 547, 560, 832, 834]) (by decide) (by decide +kernel) checked113


private def code114 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[4, 4, 2, 3, 4, 4].get, #v[0, 0, 3, 0, 1, 1].get⟩
private def adj114 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 5, 7], [2, 8, 9], [0, 1, 8, 9], [2, 6], [5, 7], [2, 6], [3, 4], [3, 4]]
private def witness114 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (4, 2), (3, 2), (1, 1), (5, 2), (6, 4), (5, 2), (2, 1), (2, 1)], #v[(2, 1), (0, 1), (4, 2), (3, 2), (1, 1), (5, 2), (6, 4), (5, 2), (2, 1), (2, 1)], #v[(4, 2), (4, 2), (0, 1), (1, 1), (3, 2), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(3, 2), (3, 2), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (1, 1), (3, 2), (2, 2), (0, 1), (4, 2), (5, 4), (4, 2), (1, 1), (1, 1)], #v[(5, 2), (5, 2), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 2), (3, 1), (3, 1)], #v[(6, 4), (6, 4), (2, 2), (3, 2), (5, 4), (1, 1), (0, 1), (1, 1), (4, 2), (4, 2)], #v[(5, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 2), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (2, 2)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 2), (0, 1)]]
private def scaled114 : Vector Nat 10 := #v[0, 0, 74, 82, 62, 14, 2, 14, 30, 30]
private theorem bfs114 : bfsCheck 10 (adjData adj114) (witnessData witness114) = true := Eq.refl true
private theorem scores114 : scoresCheck 10 4 (witnessData witness114) scaled114.toList = true := Eq.refl true
private theorem margin114 : marginCheck 10 (adjData adj114) scaled114.toList = true := Eq.refl true
private def vertices114 : Vector code114.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code114.extra 5))⟩]
private def edges114 : List (code114.Vertex × code114.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code114.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code114.extra 5))⟩, Sum.inl 4)]
private theorem increasing114 : MostafaCompact.increasing (vertices114.toList.map (vertexKey code114)) = true := Eq.refl true
private theorem verticesChecked114 : (letI := codeOrder code114; vertexVector code114.Vertex) = vertices114 :=
  vertexVector_of_increasing code114 vertices114 increasing114
private theorem edgesChecked114 : ((orderedEdges code114) == edges114) = true := Eq.refl true
private theorem adjRaw114 : ((predecessorsFrom code114 vertices114 edges114).toList == adj114.toList) = true := Eq.refl true
private theorem adjChecked114 : (letI := codeOrder code114; indexedPredecessors code114.graph) = adj114 := by
  rw [← predecessorsFrom_eq, verticesChecked114, beq_iff_eq.mp edgesChecked114]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw114)
private theorem checked114 :
    4 * codeD code114 < (Fintype.card code114.Vertex - 6) * codeC code114 :=
  MostafaFinal.strict_of_compact code114 adj114 witness114 scaled114 4
    adjChecked114.symm bfs114 scores114 margin114

private theorem key114 : MostafaFinal.ScoresOn 5 [[64, 320, 547, 560, 833, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code114 [64, 320, 547, 560, 833, 833] (Eq.refl [64, 320, 547, 560, 833, 833]) (by decide) (by decide +kernel) checked114


private def code115 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 2, 0, 3].get⟩
private def adj115 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 4, 5], [2, 6, 7], [0, 1, 2, 9], [2, 6], [3, 5], [3, 8], [7, 9], [4, 8]]
private def witness115 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(1, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 2), (4, 3), (3, 1)], #v[(4, 2), (4, 2), (2, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 2), (4, 2), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (3, 2), (2, 1), (2, 1), (4, 3), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 3), (2, 1), (1, 1), (0, 1)]]
private def scaled115 : Vector Nat 10 := #v[0, 0, 86, 56, 114, 14, 8, 24, 20, 32]
private theorem bfs115 : bfsCheck 10 (adjData adj115) (witnessData witness115) = true := Eq.refl true
private theorem scores115 : scoresCheck 10 6 (witnessData witness115) scaled115.toList = true := Eq.refl true
private theorem margin115 : marginCheck 10 (adjData adj115) scaled115.toList = true := Eq.refl true
private def vertices115 : Vector code115.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code115.extra 5))⟩]
private def edges115 : List (code115.Vertex × code115.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code115.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code115.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inl 4)]
private theorem increasing115 : MostafaCompact.increasing (vertices115.toList.map (vertexKey code115)) = true := Eq.refl true
private theorem verticesChecked115 : (letI := codeOrder code115; vertexVector code115.Vertex) = vertices115 :=
  vertexVector_of_increasing code115 vertices115 increasing115
private theorem edgesChecked115 : ((orderedEdges code115) == edges115) = true := Eq.refl true
private theorem adjRaw115 : ((predecessorsFrom code115 vertices115 edges115).toList == adj115.toList) = true := Eq.refl true
private theorem adjChecked115 : (letI := codeOrder code115; indexedPredecessors code115.graph) = adj115 := by
  rw [← predecessorsFrom_eq, verticesChecked115, beq_iff_eq.mp edgesChecked115]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw115)
private theorem checked115 :
    4 * codeD code115 < (Fintype.card code115.Vertex - 6) * codeC code115 :=
  MostafaFinal.strict_of_compact code115 adj115 witness115 scaled115 6
    adjChecked115.symm bfs115 scores115 margin115

private theorem key115 : MostafaFinal.ScoresOn 5 [[64, 320, 560, 562, 576, 835]] :=
  MostafaFinal.scoresOn_singleton_of_serial code115 [64, 320, 560, 562, 576, 835] (Eq.refl [64, 320, 560, 562, 576, 835]) (by decide) (by decide +kernel) checked115


private def code116 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 2, 1, 2].get⟩
private def adj116 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 5, 7], [2, 6, 8], [0, 1, 7, 9], [2, 6], [3, 5], [2, 4], [3, 9], [4, 8]]
private def witness116 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (3, 1), (4, 2), (1, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (4, 2), (1, 1), (0, 1), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (4, 1), (1, 1), (2, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 3)], #v[(5, 3), (5, 3), (2, 2), (1, 1), (4, 3), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled116 : Vector Nat 10 := #v[0, 0, 70, 52, 104, 12, 8, 62, 34, 36]
private theorem bfs116 : bfsCheck 10 (adjData adj116) (witnessData witness116) = true := Eq.refl true
private theorem scores116 : scoresCheck 10 6 (witnessData witness116) scaled116.toList = true := Eq.refl true
private theorem margin116 : marginCheck 10 (adjData adj116) scaled116.toList = true := Eq.refl true
private def vertices116 : Vector code116.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code116.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code116.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩]
private def edges116 : List (code116.Vertex × code116.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code116.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code116.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code116.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code116.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inl 4)]
private theorem increasing116 : MostafaCompact.increasing (vertices116.toList.map (vertexKey code116)) = true := Eq.refl true
private theorem verticesChecked116 : (letI := codeOrder code116; vertexVector code116.Vertex) = vertices116 :=
  vertexVector_of_increasing code116 vertices116 increasing116
private theorem edgesChecked116 : ((orderedEdges code116) == edges116) = true := Eq.refl true
private theorem adjRaw116 : ((predecessorsFrom code116 vertices116 edges116).toList == adj116.toList) = true := Eq.refl true
private theorem adjChecked116 : (letI := codeOrder code116; indexedPredecessors code116.graph) = adj116 := by
  rw [← predecessorsFrom_eq, verticesChecked116, beq_iff_eq.mp edgesChecked116]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw116)
private theorem checked116 :
    4 * codeD code116 < (Fintype.card code116.Vertex - 6) * codeC code116 :=
  MostafaFinal.strict_of_compact code116 adj116 witness116 scaled116 6
    adjChecked116.symm bfs116 scores116 margin116

private theorem key116 : MostafaFinal.ScoresOn 5 [[64, 320, 560, 562, 577, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code116 [64, 320, 560, 562, 577, 834] (Eq.refl [64, 320, 560, 562, 577, 834]) (by decide) (by decide +kernel) checked116


private def code117 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 3, 0, 2].get⟩
private def adj117 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 4, 5], [2, 7, 8], [0, 1, 2, 9], [2, 6], [5, 7], [3, 6], [3, 9], [4, 8]]
private def witness117 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(1, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2)], #v[(4, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]
private def scaled117 : Vector Nat 10 := #v[0, 0, 31, 19, 35, 9, 2, 5, 5, 6]
private theorem bfs117 : bfsCheck 10 (adjData adj117) (witnessData witness117) = true := Eq.refl true
private theorem scores117 : scoresCheck 10 2 (witnessData witness117) scaled117.toList = true := Eq.refl true
private theorem margin117 : marginCheck 10 (adjData adj117) scaled117.toList = true := Eq.refl true
private def vertices117 : Vector code117.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code117.extra 5))⟩]
private def edges117 : List (code117.Vertex × code117.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code117.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code117.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code117.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code117.extra 5))⟩, Sum.inl 4)]
private theorem increasing117 : MostafaCompact.increasing (vertices117.toList.map (vertexKey code117)) = true := Eq.refl true
private theorem verticesChecked117 : (letI := codeOrder code117; vertexVector code117.Vertex) = vertices117 :=
  vertexVector_of_increasing code117 vertices117 increasing117
private theorem edgesChecked117 : ((orderedEdges code117) == edges117) = true := Eq.refl true
private theorem adjRaw117 : ((predecessorsFrom code117 vertices117 edges117).toList == adj117.toList) = true := Eq.refl true
private theorem adjChecked117 : (letI := codeOrder code117; indexedPredecessors code117.graph) = adj117 := by
  rw [← predecessorsFrom_eq, verticesChecked117, beq_iff_eq.mp edgesChecked117]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw117)
private theorem checked117 :
    4 * codeD code117 < (Fintype.card code117.Vertex - 6) * codeC code117 :=
  MostafaFinal.strict_of_compact code117 adj117 witness117 scaled117 2
    adjChecked117.symm bfs117 scores117 margin117

private theorem key117 : MostafaFinal.ScoresOn 5 [[64, 320, 560, 563, 576, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code117 [64, 320, 560, 563, 576, 834] (Eq.refl [64, 320, 560, 563, 576, 834]) (by decide) (by decide +kernel) checked117


private def code118 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 3, 1, 1].get⟩
private def adj118 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 5, 8], [2, 7, 9], [0, 1, 8, 9], [2, 6], [5, 7], [3, 6], [2, 4], [3, 4]]
private def witness118 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1)], #v[(2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1)], #v[(4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 2), (5, 2), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (0, 1)]]
private def scaled118 : Vector Nat 10 := #v[0, 0, 21, 21, 32, 7, 2, 7, 15, 15]
private theorem bfs118 : bfsCheck 10 (adjData adj118) (witnessData witness118) = true := Eq.refl true
private theorem scores118 : scoresCheck 10 2 (witnessData witness118) scaled118.toList = true := Eq.refl true
private theorem margin118 : marginCheck 10 (adjData adj118) scaled118.toList = true := Eq.refl true
private def vertices118 : Vector code118.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩]
private def edges118 : List (code118.Vertex × code118.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code118.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code118.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩, Sum.inl 4)]
private theorem increasing118 : MostafaCompact.increasing (vertices118.toList.map (vertexKey code118)) = true := Eq.refl true
private theorem verticesChecked118 : (letI := codeOrder code118; vertexVector code118.Vertex) = vertices118 :=
  vertexVector_of_increasing code118 vertices118 increasing118
private theorem edgesChecked118 : ((orderedEdges code118) == edges118) = true := Eq.refl true
private theorem adjRaw118 : ((predecessorsFrom code118 vertices118 edges118).toList == adj118.toList) = true := Eq.refl true
private theorem adjChecked118 : (letI := codeOrder code118; indexedPredecessors code118.graph) = adj118 := by
  rw [← predecessorsFrom_eq, verticesChecked118, beq_iff_eq.mp edgesChecked118]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw118)
private theorem checked118 :
    4 * codeD code118 < (Fintype.card code118.Vertex - 6) * codeC code118 :=
  MostafaFinal.strict_of_compact code118 adj118 witness118 scaled118 2
    adjChecked118.symm bfs118 scores118 margin118

private theorem key118 : MostafaFinal.ScoresOn 5 [[64, 320, 560, 563, 577, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code118 [64, 320, 560, 563, 577, 833] (Eq.refl [64, 320, 560, 563, 577, 833]) (by decide) (by decide +kernel) checked118


private def code119 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 4, 0, 1].get⟩
private def adj119 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 4, 5], [2, 8, 9], [0, 1, 2, 9], [2, 6], [5, 7], [6, 8], [3, 7], [3, 4]]
private def witness119 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 2)], #v[(3, 2), (3, 2), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 3), (3, 2), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 2)], #v[(4, 1), (4, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 3)], #v[(5, 3), (5, 3), (3, 2), (2, 1), (4, 3), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 2), (4, 2), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (0, 1)]]
private def scaled119 : Vector Nat 10 := #v[0, 0, 88, 64, 98, 40, 18, 14, 32, 24]
private theorem bfs119 : bfsCheck 10 (adjData adj119) (witnessData witness119) = true := Eq.refl true
private theorem scores119 : scoresCheck 10 6 (witnessData witness119) scaled119.toList = true := Eq.refl true
private theorem margin119 : marginCheck 10 (adjData adj119) scaled119.toList = true := Eq.refl true
private def vertices119 : Vector code119.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code119.extra 5))⟩]
private def edges119 : List (code119.Vertex × code119.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code119.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code119.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code119.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code119.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code119.extra 5))⟩, Sum.inl 4)]
private theorem increasing119 : MostafaCompact.increasing (vertices119.toList.map (vertexKey code119)) = true := Eq.refl true
private theorem verticesChecked119 : (letI := codeOrder code119; vertexVector code119.Vertex) = vertices119 :=
  vertexVector_of_increasing code119 vertices119 increasing119
private theorem edgesChecked119 : ((orderedEdges code119) == edges119) = true := Eq.refl true
private theorem adjRaw119 : ((predecessorsFrom code119 vertices119 edges119).toList == adj119.toList) = true := Eq.refl true
private theorem adjChecked119 : (letI := codeOrder code119; indexedPredecessors code119.graph) = adj119 := by
  rw [← predecessorsFrom_eq, verticesChecked119, beq_iff_eq.mp edgesChecked119]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw119)
private theorem checked119 :
    4 * codeD code119 < (Fintype.card code119.Vertex - 6) * codeC code119 :=
  MostafaFinal.strict_of_compact code119 adj119 witness119 scaled119 6
    adjChecked119.symm bfs119 scores119 margin119

private theorem key119 : MostafaFinal.ScoresOn 5 [[64, 320, 560, 564, 576, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code119 [64, 320, 560, 564, 576, 833] (Eq.refl [64, 320, 560, 564, 576, 833]) (by decide) (by decide +kernel) checked119


private def code120 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 5, 0, 0].get⟩
private def adj120 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 4, 5], [2, 4, 9], [0, 1, 2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8]]
private def witness120 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (5, 2), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled120 : Vector Nat 10 := #v[0, 0, 21, 21, 30, 15, 9, 6, 9, 15]
private theorem bfs120 : bfsCheck 10 (adjData adj120) (witnessData witness120) = true := Eq.refl true
private theorem scores120 : scoresCheck 10 2 (witnessData witness120) scaled120.toList = true := Eq.refl true
private theorem margin120 : marginCheck 10 (adjData adj120) scaled120.toList = true := Eq.refl true
private def vertices120 : Vector code120.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code120.extra 3))⟩]
private def edges120 : List (code120.Vertex × code120.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing120 : MostafaCompact.increasing (vertices120.toList.map (vertexKey code120)) = true := Eq.refl true
private theorem verticesChecked120 : (letI := codeOrder code120; vertexVector code120.Vertex) = vertices120 :=
  vertexVector_of_increasing code120 vertices120 increasing120
private theorem edgesChecked120 : ((orderedEdges code120) == edges120) = true := Eq.refl true
private theorem adjRaw120 : ((predecessorsFrom code120 vertices120 edges120).toList == adj120.toList) = true := Eq.refl true
private theorem adjChecked120 : (letI := codeOrder code120; indexedPredecessors code120.graph) = adj120 := by
  rw [← predecessorsFrom_eq, verticesChecked120, beq_iff_eq.mp edgesChecked120]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw120)
private theorem checked120 :
    4 * codeD code120 < (Fintype.card code120.Vertex - 6) * codeC code120 :=
  MostafaFinal.strict_of_compact code120 adj120 witness120 scaled120 2
    adjChecked120.symm bfs120 scores120 margin120

private theorem key120 : MostafaFinal.ScoresOn 5 [[64, 320, 560, 565, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code120 [64, 320, 560, 565, 576, 832] (Eq.refl [64, 320, 560, 565, 576, 832]) (by decide) (by decide +kernel) checked120


private def code121 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 1, 0, 3].get⟩
private def adj121 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 6], [5, 6, 7], [0, 1, 2, 9], [2, 3], [2, 3], [3, 8], [7, 9], [4, 8]]
private def witness121 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (4, 2), (1, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (4, 2), (1, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1)], #v[(4, 2), (4, 2), (2, 2), (0, 1), (3, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1)], #v[(1, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled121 : Vector Nat 10 := #v[0, 0, 23, 11, 38, 5, 5, 8, 10, 14]
private theorem bfs121 : bfsCheck 10 (adjData adj121) (witnessData witness121) = true := Eq.refl true
private theorem scores121 : scoresCheck 10 2 (witnessData witness121) scaled121.toList = true := Eq.refl true
private theorem margin121 : marginCheck 10 (adjData adj121) scaled121.toList = true := Eq.refl true
private def vertices121 : Vector code121.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code121.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code121.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code121.extra 5))⟩]
private def edges121 : List (code121.Vertex × code121.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code121.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code121.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code121.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code121.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code121.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code121.extra 5))⟩, Sum.inl 4)]
private theorem increasing121 : MostafaCompact.increasing (vertices121.toList.map (vertexKey code121)) = true := Eq.refl true
private theorem verticesChecked121 : (letI := codeOrder code121; vertexVector code121.Vertex) = vertices121 :=
  vertexVector_of_increasing code121 vertices121 increasing121
private theorem edgesChecked121 : ((orderedEdges code121) == edges121) = true := Eq.refl true
private theorem adjRaw121 : ((predecessorsFrom code121 vertices121 edges121).toList == adj121.toList) = true := Eq.refl true
private theorem adjChecked121 : (letI := codeOrder code121; indexedPredecessors code121.graph) = adj121 := by
  rw [← predecessorsFrom_eq, verticesChecked121, beq_iff_eq.mp edgesChecked121]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw121)
private theorem checked121 :
    4 * codeD code121 < (Fintype.card code121.Vertex - 6) * codeC code121 :=
  MostafaFinal.strict_of_compact code121 adj121 witness121 scaled121 2
    adjChecked121.symm bfs121 scores121 margin121

private theorem key121 : MostafaFinal.ScoresOn 5 [[64, 320, 561, 561, 576, 835]] :=
  MostafaFinal.scoresOn_singleton_of_serial code121 [64, 320, 561, 561, 576, 835] (Eq.refl [64, 320, 561, 561, 576, 835]) (by decide) (by decide +kernel) checked121

def keys : List (List ℕ) := [[34, 320, 561, 576, 833, 833],
  [34, 321, 560, 576, 832, 834],
  [34, 321, 560, 576, 833, 833],
  [35, 320, 560, 576, 832, 834],
  [35, 320, 560, 576, 833, 833],
  [32, 320, 576, 578, 819, 832],
  [32, 320, 577, 577, 819, 832],
  [64, 320, 547, 560, 832, 834],
  [64, 320, 547, 560, 833, 833],
  [64, 320, 560, 562, 576, 835],
  [64, 320, 560, 562, 577, 834],
  [64, 320, 560, 563, 576, 834],
  [64, 320, 560, 563, 577, 833],
  [64, 320, 560, 564, 576, 833],
  [64, 320, 560, 565, 576, 832],
  [64, 320, 561, 561, 576, 835]]

theorem all_strict : MostafaFinal.ScoresOn 5 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key106, MostafaFinal.scoresOn_append.mpr
        ⟨key107, MostafaFinal.scoresOn_append.mpr
          ⟨key108, MostafaFinal.scoresOn_append.mpr
            ⟨key109, MostafaFinal.scoresOn_append.mpr
              ⟨key110, MostafaFinal.scoresOn_append.mpr
                ⟨key111, MostafaFinal.scoresOn_append.mpr
                  ⟨key112, MostafaFinal.scoresOn_append.mpr
                    ⟨key113, MostafaFinal.scoresOn_append.mpr
                      ⟨key114, MostafaFinal.scoresOn_append.mpr
                        ⟨key115, MostafaFinal.scoresOn_append.mpr
                          ⟨key116, MostafaFinal.scoresOn_append.mpr
                            ⟨key117, MostafaFinal.scoresOn_append.mpr
                              ⟨key118, MostafaFinal.scoresOn_append.mpr
                                ⟨key119, MostafaFinal.scoresOn_append.mpr
                                  ⟨key120, key121⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit5At106N16
