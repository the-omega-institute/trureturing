/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At234N16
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
namespace Orbit3At234N16

private def code234 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 2, 2, 3].get⟩
private def adj234 : Vector (List (Fin 10)) 10 := #v[[2], [3, 5, 7], [0, 4, 6, 9], [1, 4], [2, 3], [1, 6], [2, 5], [1, 8], [7, 9], [2, 8]]
private def witness234 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled234 : Vector Nat 10 := #v[0, 16, 32, 7, 9, 7, 9, 8, 8, 12]
private theorem bfs234 : bfsCheck 10 (adjData adj234) (witnessData witness234) = true := Eq.refl true
private theorem scores234 : scoresCheck 10 2 (witnessData witness234) scaled234.toList = true := Eq.refl true
private theorem margin234 : marginCheck 10 (adjData adj234) scaled234.toList = true := Eq.refl true
private def vertices234 : Vector code234.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code234.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code234.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code234.extra 3))⟩]
private def edges234 : List (code234.Vertex × code234.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code234.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code234.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code234.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code234.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code234.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code234.extra 3))⟩, Sum.inl 2)]
private theorem increasing234 : MostafaCompact.increasing (vertices234.toList.map (vertexKey code234)) = true := Eq.refl true
private theorem verticesChecked234 : (letI := codeOrder code234; vertexVector code234.Vertex) = vertices234 :=
  vertexVector_of_increasing code234 vertices234 increasing234
private theorem edgesChecked234 : ((orderedEdges code234) == edges234) = true := Eq.refl true
private theorem adjRaw234 : ((predecessorsFrom code234 vertices234 edges234).toList == adj234.toList) = true := Eq.refl true
private theorem adjChecked234 : (letI := codeOrder code234; indexedPredecessors code234.graph) = adj234 := by
  rw [← predecessorsFrom_eq, verticesChecked234, beq_iff_eq.mp edgesChecked234]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw234)
private theorem checked234 :
    4 * codeD code234 < (Fintype.card code234.Vertex - 6) * codeC code234 :=
  MostafaFinal.strict_of_compact code234 adj234 witness234 scaled234 2
    adjChecked234.symm bfs234 scores234 margin234

private theorem key234 : MostafaFinal.ScoresOn 3 [[32, 290, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code234 [32, 290, 290, 291] (Eq.refl [32, 290, 290, 291]) (by decide) (by decide +kernel) checked234


private def code235 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 1, 5].get⟩
private def adj235 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2, 4, 9], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8]]
private def witness235 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled235 : Vector Nat 10 := #v[0, 16, 19, 39, 0, 13, 7, 6, 11, 17]
private theorem bfs235 : bfsCheck 10 (adjData adj235) (witnessData witness235) = true := Eq.refl true
private theorem scores235 : scoresCheck 10 2 (witnessData witness235) scaled235.toList = true := Eq.refl true
private theorem margin235 : marginCheck 10 (adjData adj235) scaled235.toList = true := Eq.refl true
private def vertices235 : Vector code235.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code235.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code235.extra 3))⟩]
private def edges235 : List (code235.Vertex × code235.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code235.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code235.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code235.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code235.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code235.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code235.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code235.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code235.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inl 2)]
private theorem increasing235 : MostafaCompact.increasing (vertices235.toList.map (vertexKey code235)) = true := Eq.refl true
private theorem verticesChecked235 : (letI := codeOrder code235; vertexVector code235.Vertex) = vertices235 :=
  vertexVector_of_increasing code235 vertices235 increasing235
private theorem edgesChecked235 : ((orderedEdges code235) == edges235) = true := Eq.refl true
private theorem adjRaw235 : ((predecessorsFrom code235 vertices235 edges235).toList == adj235.toList) = true := Eq.refl true
private theorem adjChecked235 : (letI := codeOrder code235; indexedPredecessors code235.graph) = adj235 := by
  rw [← predecessorsFrom_eq, verticesChecked235, beq_iff_eq.mp edgesChecked235]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw235)
private theorem checked235 :
    4 * codeD code235 < (Fintype.card code235.Vertex - 6) * codeC code235 :=
  MostafaFinal.strict_of_compact code235 adj235 witness235 scaled235 2
    adjChecked235.symm bfs235 scores235 margin235

private theorem key235 : MostafaFinal.ScoresOn 3 [[33, 288, 289, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code235 [33, 288, 289, 293] (Eq.refl [33, 288, 289, 293]) (by decide) (by decide +kernel) checked235


private def code236 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 2, 4].get⟩
private def adj236 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 5, 9], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [3, 8]]
private def witness236 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (3, 1), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled236 : Vector Nat 10 := #v[0, 48, 68, 128, 8, 14, 30, 14, 20, 42]
private theorem bfs236 : bfsCheck 10 (adjData adj236) (witnessData witness236) = true := Eq.refl true
private theorem scores236 : scoresCheck 10 6 (witnessData witness236) scaled236.toList = true := Eq.refl true
private theorem margin236 : marginCheck 10 (adjData adj236) scaled236.toList = true := Eq.refl true
private def vertices236 : Vector code236.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code236.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code236.extra 3))⟩]
private def edges236 : List (code236.Vertex × code236.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code236.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code236.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code236.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code236.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code236.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code236.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code236.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code236.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inl 2)]
private theorem increasing236 : MostafaCompact.increasing (vertices236.toList.map (vertexKey code236)) = true := Eq.refl true
private theorem verticesChecked236 : (letI := codeOrder code236; vertexVector code236.Vertex) = vertices236 :=
  vertexVector_of_increasing code236 vertices236 increasing236
private theorem edgesChecked236 : ((orderedEdges code236) == edges236) = true := Eq.refl true
private theorem adjRaw236 : ((predecessorsFrom code236 vertices236 edges236).toList == adj236.toList) = true := Eq.refl true
private theorem adjChecked236 : (letI := codeOrder code236; indexedPredecessors code236.graph) = adj236 := by
  rw [← predecessorsFrom_eq, verticesChecked236, beq_iff_eq.mp edgesChecked236]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw236)
private theorem checked236 :
    4 * codeD code236 < (Fintype.card code236.Vertex - 6) * codeC code236 :=
  MostafaFinal.strict_of_compact code236 adj236 witness236 scaled236 6
    adjChecked236.symm bfs236 scores236 margin236

private theorem key236 : MostafaFinal.ScoresOn 3 [[33, 288, 290, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code236 [33, 288, 290, 292] (Eq.refl [33, 288, 290, 292]) (by decide) (by decide +kernel) checked236


private def code237 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 3, 3].get⟩
private def adj237 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 6, 9], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [3, 8]]
private def witness237 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled237 : Vector Nat 10 := #v[0, 16, 23, 43, 5, 2, 9, 5, 2, 9]
private theorem bfs237 : bfsCheck 10 (adjData adj237) (witnessData witness237) = true := Eq.refl true
private theorem scores237 : scoresCheck 10 2 (witnessData witness237) scaled237.toList = true := Eq.refl true
private theorem margin237 : marginCheck 10 (adjData adj237) scaled237.toList = true := Eq.refl true
private def vertices237 : Vector code237.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code237.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code237.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code237.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code237.extra 3))⟩]
private def edges237 : List (code237.Vertex × code237.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code237.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code237.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code237.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code237.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code237.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code237.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code237.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code237.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code237.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code237.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code237.extra 3))⟩, Sum.inl 2)]
private theorem increasing237 : MostafaCompact.increasing (vertices237.toList.map (vertexKey code237)) = true := Eq.refl true
private theorem verticesChecked237 : (letI := codeOrder code237; vertexVector code237.Vertex) = vertices237 :=
  vertexVector_of_increasing code237 vertices237 increasing237
private theorem edgesChecked237 : ((orderedEdges code237) == edges237) = true := Eq.refl true
private theorem adjRaw237 : ((predecessorsFrom code237 vertices237 edges237).toList == adj237.toList) = true := Eq.refl true
private theorem adjChecked237 : (letI := codeOrder code237; indexedPredecessors code237.graph) = adj237 := by
  rw [← predecessorsFrom_eq, verticesChecked237, beq_iff_eq.mp edgesChecked237]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw237)
private theorem checked237 :
    4 * codeD code237 < (Fintype.card code237.Vertex - 6) * codeC code237 :=
  MostafaFinal.strict_of_compact code237 adj237 witness237 scaled237 2
    adjChecked237.symm bfs237 scores237 margin237

private theorem key237 : MostafaFinal.ScoresOn 3 [[33, 288, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code237 [33, 288, 291, 291] (Eq.refl [33, 288, 291, 291]) (by decide) (by decide +kernel) checked237


private def code238 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 1, 4].get⟩
private def adj238 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 4, 5, 9], [2, 3], [2, 3], [2, 7], [6, 8], [7, 9], [3, 8]]
private def witness238 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled238 : Vector Nat 10 := #v[0, 16, 15, 39, 7, 7, 8, 6, 10, 16]
private theorem bfs238 : bfsCheck 10 (adjData adj238) (witnessData witness238) = true := Eq.refl true
private theorem scores238 : scoresCheck 10 2 (witnessData witness238) scaled238.toList = true := Eq.refl true
private theorem margin238 : marginCheck 10 (adjData adj238) scaled238.toList = true := Eq.refl true
private def vertices238 : Vector code238.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code238.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code238.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code238.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code238.extra 3))⟩]
private def edges238 : List (code238.Vertex × code238.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code238.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code238.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code238.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code238.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code238.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code238.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code238.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code238.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code238.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code238.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inl 2)]
private theorem increasing238 : MostafaCompact.increasing (vertices238.toList.map (vertexKey code238)) = true := Eq.refl true
private theorem verticesChecked238 : (letI := codeOrder code238; vertexVector code238.Vertex) = vertices238 :=
  vertexVector_of_increasing code238 vertices238 increasing238
private theorem edgesChecked238 : ((orderedEdges code238) == edges238) = true := Eq.refl true
private theorem adjRaw238 : ((predecessorsFrom code238 vertices238 edges238).toList == adj238.toList) = true := Eq.refl true
private theorem adjChecked238 : (letI := codeOrder code238; indexedPredecessors code238.graph) = adj238 := by
  rw [← predecessorsFrom_eq, verticesChecked238, beq_iff_eq.mp edgesChecked238]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw238)
private theorem checked238 :
    4 * codeD code238 < (Fintype.card code238.Vertex - 6) * codeC code238 :=
  MostafaFinal.strict_of_compact code238 adj238 witness238 scaled238 2
    adjChecked238.symm bfs238 scores238 margin238

private theorem key238 : MostafaFinal.ScoresOn 3 [[33, 289, 289, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code238 [33, 289, 289, 292] (Eq.refl [33, 289, 289, 292]) (by decide) (by decide +kernel) checked238


private def code239 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 2, 3].get⟩
private def adj239 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 7], [1, 4, 6, 9], [2, 3], [2, 6], [3, 5], [2, 8], [7, 9], [3, 8]]
private def witness239 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled239 : Vector Nat 10 := #v[0, 16, 14, 40, 10, 4, 8, 6, 6, 12]
private theorem bfs239 : bfsCheck 10 (adjData adj239) (witnessData witness239) = true := Eq.refl true
private theorem scores239 : scoresCheck 10 2 (witnessData witness239) scaled239.toList = true := Eq.refl true
private theorem margin239 : marginCheck 10 (adjData adj239) scaled239.toList = true := Eq.refl true
private def vertices239 : Vector code239.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code239.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code239.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code239.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code239.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code239.extra 3))⟩]
private def edges239 : List (code239.Vertex × code239.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code239.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code239.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code239.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code239.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code239.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code239.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code239.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code239.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code239.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code239.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code239.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code239.extra 3))⟩, Sum.inl 2)]
private theorem increasing239 : MostafaCompact.increasing (vertices239.toList.map (vertexKey code239)) = true := Eq.refl true
private theorem verticesChecked239 : (letI := codeOrder code239; vertexVector code239.Vertex) = vertices239 :=
  vertexVector_of_increasing code239 vertices239 increasing239
private theorem edgesChecked239 : ((orderedEdges code239) == edges239) = true := Eq.refl true
private theorem adjRaw239 : ((predecessorsFrom code239 vertices239 edges239).toList == adj239.toList) = true := Eq.refl true
private theorem adjChecked239 : (letI := codeOrder code239; indexedPredecessors code239.graph) = adj239 := by
  rw [← predecessorsFrom_eq, verticesChecked239, beq_iff_eq.mp edgesChecked239]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw239)
private theorem checked239 :
    4 * codeD code239 < (Fintype.card code239.Vertex - 6) * codeC code239 :=
  MostafaFinal.strict_of_compact code239 adj239 witness239 scaled239 2
    adjChecked239.symm bfs239 scores239 margin239

private theorem key239 : MostafaFinal.ScoresOn 3 [[33, 289, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code239 [33, 289, 290, 291] (Eq.refl [33, 289, 290, 291]) (by decide) (by decide +kernel) checked239


private def code240 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 2, 2, 2].get⟩
private def adj240 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 8], [1, 5, 7, 9], [2, 5], [3, 4], [2, 7], [3, 6], [2, 9], [3, 8]]
private def witness240 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 3), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (4, 3), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 3), (4, 3), (0, 1), (3, 3), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 3), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled240 : Vector Nat 10 := #v[0, 48, 36, 120, 18, 30, 18, 30, 18, 30]
private theorem bfs240 : bfsCheck 10 (adjData adj240) (witnessData witness240) = true := Eq.refl true
private theorem scores240 : scoresCheck 10 6 (witnessData witness240) scaled240.toList = true := Eq.refl true
private theorem margin240 : marginCheck 10 (adjData adj240) scaled240.toList = true := Eq.refl true
private def vertices240 : Vector code240.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code240.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code240.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code240.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code240.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code240.extra 3))⟩]
private def edges240 : List (code240.Vertex × code240.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code240.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code240.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code240.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code240.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code240.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code240.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code240.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code240.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code240.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code240.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code240.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code240.extra 3))⟩, Sum.inl 2)]
private theorem increasing240 : MostafaCompact.increasing (vertices240.toList.map (vertexKey code240)) = true := Eq.refl true
private theorem verticesChecked240 : (letI := codeOrder code240; vertexVector code240.Vertex) = vertices240 :=
  vertexVector_of_increasing code240 vertices240 increasing240
private theorem edgesChecked240 : ((orderedEdges code240) == edges240) = true := Eq.refl true
private theorem adjRaw240 : ((predecessorsFrom code240 vertices240 edges240).toList == adj240.toList) = true := Eq.refl true
private theorem adjChecked240 : (letI := codeOrder code240; indexedPredecessors code240.graph) = adj240 := by
  rw [← predecessorsFrom_eq, verticesChecked240, beq_iff_eq.mp edgesChecked240]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw240)
private theorem checked240 :
    4 * codeD code240 < (Fintype.card code240.Vertex - 6) * codeC code240 :=
  MostafaFinal.strict_of_compact code240 adj240 witness240 scaled240 6
    adjChecked240.symm bfs240 scores240 margin240

private theorem key240 : MostafaFinal.ScoresOn 3 [[33, 290, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code240 [33, 290, 290, 290] (Eq.refl [33, 290, 290, 290]) (by decide) (by decide +kernel) checked240


private def code241 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 1, 4].get⟩
private def adj241 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 4], [2, 3, 5, 9], [2, 4], [2, 7], [6, 8], [7, 9], [4, 8]]
private def witness241 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled241 : Vector Nat 10 := #v[0, 16, 17, 28, 44, 0, 9, 4, 7, 15]
private theorem bfs241 : bfsCheck 10 (adjData adj241) (witnessData witness241) = true := Eq.refl true
private theorem scores241 : scoresCheck 10 2 (witnessData witness241) scaled241.toList = true := Eq.refl true
private theorem margin241 : marginCheck 10 (adjData adj241) scaled241.toList = true := Eq.refl true
private def vertices241 : Vector code241.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code241.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code241.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code241.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code241.extra 3))⟩]
private def edges241 : List (code241.Vertex × code241.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code241.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code241.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code241.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code241.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code241.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code241.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code241.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code241.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code241.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code241.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inl 2)]
private theorem increasing241 : MostafaCompact.increasing (vertices241.toList.map (vertexKey code241)) = true := Eq.refl true
private theorem verticesChecked241 : (letI := codeOrder code241; vertexVector code241.Vertex) = vertices241 :=
  vertexVector_of_increasing code241 vertices241 increasing241
private theorem edgesChecked241 : ((orderedEdges code241) == edges241) = true := Eq.refl true
private theorem adjRaw241 : ((predecessorsFrom code241 vertices241 edges241).toList == adj241.toList) = true := Eq.refl true
private theorem adjChecked241 : (letI := codeOrder code241; indexedPredecessors code241.graph) = adj241 := by
  rw [← predecessorsFrom_eq, verticesChecked241, beq_iff_eq.mp edgesChecked241]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw241)
private theorem checked241 :
    4 * codeD code241 < (Fintype.card code241.Vertex - 6) * codeC code241 :=
  MostafaFinal.strict_of_compact code241 adj241 witness241 scaled241 2
    adjChecked241.symm bfs241 scores241 margin241

private theorem key241 : MostafaFinal.ScoresOn 3 [[34, 288, 289, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code241 [34, 288, 289, 292] (Eq.refl [34, 288, 289, 292]) (by decide) (by decide +kernel) checked241


private def code242 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 2, 3].get⟩
private def adj242 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 6, 9], [2, 6], [4, 5], [2, 8], [7, 9], [4, 8]]
private def witness242 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled242 : Vector Nat 10 := #v[0, 16, 19, 28, 46, 2, 5, 4, 2, 10]
private theorem bfs242 : bfsCheck 10 (adjData adj242) (witnessData witness242) = true := Eq.refl true
private theorem scores242 : scoresCheck 10 2 (witnessData witness242) scaled242.toList = true := Eq.refl true
private theorem margin242 : marginCheck 10 (adjData adj242) scaled242.toList = true := Eq.refl true
private def vertices242 : Vector code242.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code242.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code242.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code242.extra 3))⟩]
private def edges242 : List (code242.Vertex × code242.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code242.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code242.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code242.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code242.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code242.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code242.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code242.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code242.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code242.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inl 2)]
private theorem increasing242 : MostafaCompact.increasing (vertices242.toList.map (vertexKey code242)) = true := Eq.refl true
private theorem verticesChecked242 : (letI := codeOrder code242; vertexVector code242.Vertex) = vertices242 :=
  vertexVector_of_increasing code242 vertices242 increasing242
private theorem edgesChecked242 : ((orderedEdges code242) == edges242) = true := Eq.refl true
private theorem adjRaw242 : ((predecessorsFrom code242 vertices242 edges242).toList == adj242.toList) = true := Eq.refl true
private theorem adjChecked242 : (letI := codeOrder code242; indexedPredecessors code242.graph) = adj242 := by
  rw [← predecessorsFrom_eq, verticesChecked242, beq_iff_eq.mp edgesChecked242]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw242)
private theorem checked242 :
    4 * codeD code242 < (Fintype.card code242.Vertex - 6) * codeC code242 :=
  MostafaFinal.strict_of_compact code242 adj242 witness242 scaled242 2
    adjChecked242.symm bfs242 scores242 margin242

private theorem key242 : MostafaFinal.ScoresOn 3 [[34, 288, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code242 [34, 288, 290, 291] (Eq.refl [34, 288, 290, 291]) (by decide) (by decide +kernel) checked242


private def code243 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 1, 3].get⟩
private def adj243 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 6, 7], [1, 4], [3, 5, 6, 9], [2, 4], [2, 4], [2, 8], [7, 9], [4, 8]]
private def witness243 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (6, 3), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 3), (5, 3), (1, 1), (4, 3), (3, 3), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 3), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled243 : Vector Nat 10 := #v[0, 48, 37, 84, 133, 22, 22, 14, 16, 38]
private theorem bfs243 : bfsCheck 10 (adjData adj243) (witnessData witness243) = true := Eq.refl true
private theorem scores243 : scoresCheck 10 6 (witnessData witness243) scaled243.toList = true := Eq.refl true
private theorem margin243 : marginCheck 10 (adjData adj243) scaled243.toList = true := Eq.refl true
private def vertices243 : Vector code243.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code243.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code243.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code243.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code243.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code243.extra 3))⟩]
private def edges243 : List (code243.Vertex × code243.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code243.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code243.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code243.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code243.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code243.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code243.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code243.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code243.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code243.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code243.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code243.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inl 2)]
private theorem increasing243 : MostafaCompact.increasing (vertices243.toList.map (vertexKey code243)) = true := Eq.refl true
private theorem verticesChecked243 : (letI := codeOrder code243; vertexVector code243.Vertex) = vertices243 :=
  vertexVector_of_increasing code243 vertices243 increasing243
private theorem edgesChecked243 : ((orderedEdges code243) == edges243) = true := Eq.refl true
private theorem adjRaw243 : ((predecessorsFrom code243 vertices243 edges243).toList == adj243.toList) = true := Eq.refl true
private theorem adjChecked243 : (letI := codeOrder code243; indexedPredecessors code243.graph) = adj243 := by
  rw [← predecessorsFrom_eq, verticesChecked243, beq_iff_eq.mp edgesChecked243]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw243)
private theorem checked243 :
    4 * codeD code243 < (Fintype.card code243.Vertex - 6) * codeC code243 :=
  MostafaFinal.strict_of_compact code243 adj243 witness243 scaled243 6
    adjChecked243.symm bfs243 scores243 margin243

private theorem key243 : MostafaFinal.ScoresOn 3 [[34, 289, 289, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code243 [34, 289, 289, 291] (Eq.refl [34, 289, 289, 291]) (by decide) (by decide +kernel) checked243


private def code244 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 2, 2].get⟩
private def adj244 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 6, 8], [1, 4], [3, 5, 7, 9], [2, 4], [2, 7], [4, 6], [2, 9], [4, 8]]
private def witness244 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled244 : Vector Nat 10 := #v[0, 16, 8, 28, 44, 8, 3, 9, 3, 9]
private theorem bfs244 : bfsCheck 10 (adjData adj244) (witnessData witness244) = true := Eq.refl true
private theorem scores244 : scoresCheck 10 2 (witnessData witness244) scaled244.toList = true := Eq.refl true
private theorem margin244 : marginCheck 10 (adjData adj244) scaled244.toList = true := Eq.refl true
private def vertices244 : Vector code244.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code244.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code244.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code244.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code244.extra 3))⟩]
private def edges244 : List (code244.Vertex × code244.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code244.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code244.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code244.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code244.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code244.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code244.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code244.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code244.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code244.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code244.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inl 2)]
private theorem increasing244 : MostafaCompact.increasing (vertices244.toList.map (vertexKey code244)) = true := Eq.refl true
private theorem verticesChecked244 : (letI := codeOrder code244; vertexVector code244.Vertex) = vertices244 :=
  vertexVector_of_increasing code244 vertices244 increasing244
private theorem edgesChecked244 : ((orderedEdges code244) == edges244) = true := Eq.refl true
private theorem adjRaw244 : ((predecessorsFrom code244 vertices244 edges244).toList == adj244.toList) = true := Eq.refl true
private theorem adjChecked244 : (letI := codeOrder code244; indexedPredecessors code244.graph) = adj244 := by
  rw [← predecessorsFrom_eq, verticesChecked244, beq_iff_eq.mp edgesChecked244]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw244)
private theorem checked244 :
    4 * codeD code244 < (Fintype.card code244.Vertex - 6) * codeC code244 :=
  MostafaFinal.strict_of_compact code244 adj244 witness244 scaled244 2
    adjChecked244.symm bfs244 scores244 margin244

private theorem key244 : MostafaFinal.ScoresOn 3 [[34, 289, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code244 [34, 289, 290, 290] (Eq.refl [34, 289, 290, 290]) (by decide) (by decide +kernel) checked244


private def code245 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 1, 3].get⟩
private def adj245 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 7], [1, 5], [2, 5, 6, 9], [3, 4], [2, 4], [2, 8], [7, 9], [4, 8]]
private def witness245 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled245 : Vector Nat 10 := #v[0, 16, 13, 28, 45, 36, 0, 3, 2, 11]
private theorem bfs245 : bfsCheck 10 (adjData adj245) (witnessData witness245) = true := Eq.refl true
private theorem scores245 : scoresCheck 10 2 (witnessData witness245) scaled245.toList = true := Eq.refl true
private theorem margin245 : marginCheck 10 (adjData adj245) scaled245.toList = true := Eq.refl true
private def vertices245 : Vector code245.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code245.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code245.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code245.extra 3))⟩]
private def edges245 : List (code245.Vertex × code245.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code245.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code245.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code245.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code245.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code245.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code245.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code245.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code245.extra 3))⟩, Sum.inl 2)]
private theorem increasing245 : MostafaCompact.increasing (vertices245.toList.map (vertexKey code245)) = true := Eq.refl true
private theorem verticesChecked245 : (letI := codeOrder code245; vertexVector code245.Vertex) = vertices245 :=
  vertexVector_of_increasing code245 vertices245 increasing245
private theorem edgesChecked245 : ((orderedEdges code245) == edges245) = true := Eq.refl true
private theorem adjRaw245 : ((predecessorsFrom code245 vertices245 edges245).toList == adj245.toList) = true := Eq.refl true
private theorem adjChecked245 : (letI := codeOrder code245; indexedPredecessors code245.graph) = adj245 := by
  rw [← predecessorsFrom_eq, verticesChecked245, beq_iff_eq.mp edgesChecked245]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw245)
private theorem checked245 :
    4 * codeD code245 < (Fintype.card code245.Vertex - 6) * codeC code245 :=
  MostafaFinal.strict_of_compact code245 adj245 witness245 scaled245 2
    adjChecked245.symm bfs245 scores245 margin245

private theorem key245 : MostafaFinal.ScoresOn 3 [[35, 288, 289, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code245 [35, 288, 289, 291] (Eq.refl [35, 288, 289, 291]) (by decide) (by decide +kernel) checked245


private def code246 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 2, 2].get⟩
private def adj246 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 5, 7, 9], [3, 4], [2, 7], [4, 6], [2, 9], [4, 8]]
private def witness246 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (3, 3)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (2, 1), (3, 3), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (3, 3), (2, 1), (1, 1), (0, 1)]]
private def scaled246 : Vector Nat 10 := #v[0, 48, 44, 84, 140, 108, 5, 17, 5, 17]
private theorem bfs246 : bfsCheck 10 (adjData adj246) (witnessData witness246) = true := Eq.refl true
private theorem scores246 : scoresCheck 10 6 (witnessData witness246) scaled246.toList = true := Eq.refl true
private theorem margin246 : marginCheck 10 (adjData adj246) scaled246.toList = true := Eq.refl true
private def vertices246 : Vector code246.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code246.extra 3))⟩]
private def edges246 : List (code246.Vertex × code246.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code246.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code246.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code246.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code246.extra 3))⟩, Sum.inl 2)]
private theorem increasing246 : MostafaCompact.increasing (vertices246.toList.map (vertexKey code246)) = true := Eq.refl true
private theorem verticesChecked246 : (letI := codeOrder code246; vertexVector code246.Vertex) = vertices246 :=
  vertexVector_of_increasing code246 vertices246 increasing246
private theorem edgesChecked246 : ((orderedEdges code246) == edges246) = true := Eq.refl true
private theorem adjRaw246 : ((predecessorsFrom code246 vertices246 edges246).toList == adj246.toList) = true := Eq.refl true
private theorem adjChecked246 : (letI := codeOrder code246; indexedPredecessors code246.graph) = adj246 := by
  rw [← predecessorsFrom_eq, verticesChecked246, beq_iff_eq.mp edgesChecked246]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw246)
private theorem checked246 :
    4 * codeD code246 < (Fintype.card code246.Vertex - 6) * codeC code246 :=
  MostafaFinal.strict_of_compact code246 adj246 witness246 scaled246 6
    adjChecked246.symm bfs246 scores246 margin246

private theorem key246 : MostafaFinal.ScoresOn 3 [[35, 288, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code246 [35, 288, 290, 290] (Eq.refl [35, 288, 290, 290]) (by decide) (by decide +kernel) checked246


private def code247 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 1, 1, 2].get⟩
private def adj247 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 7, 8], [1, 6], [5, 6, 7, 9], [2, 4], [3, 4], [2, 4], [2, 9], [4, 8]]
private def witness247 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (4, 1), (5, 1), (3, 1), (5, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled247 : Vector Nat 10 := #v[0, 16, 5, 28, 45, 5, 36, 5, 2, 10]
private theorem bfs247 : bfsCheck 10 (adjData adj247) (witnessData witness247) = true := Eq.refl true
private theorem scores247 : scoresCheck 10 2 (witnessData witness247) scaled247.toList = true := Eq.refl true
private theorem margin247 : marginCheck 10 (adjData adj247) scaled247.toList = true := Eq.refl true
private def vertices247 : Vector code247.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code247.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩]
private def edges247 : List (code247.Vertex × code247.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code247.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code247.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code247.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code247.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inl 2)]
private theorem increasing247 : MostafaCompact.increasing (vertices247.toList.map (vertexKey code247)) = true := Eq.refl true
private theorem verticesChecked247 : (letI := codeOrder code247; vertexVector code247.Vertex) = vertices247 :=
  vertexVector_of_increasing code247 vertices247 increasing247
private theorem edgesChecked247 : ((orderedEdges code247) == edges247) = true := Eq.refl true
private theorem adjRaw247 : ((predecessorsFrom code247 vertices247 edges247).toList == adj247.toList) = true := Eq.refl true
private theorem adjChecked247 : (letI := codeOrder code247; indexedPredecessors code247.graph) = adj247 := by
  rw [← predecessorsFrom_eq, verticesChecked247, beq_iff_eq.mp edgesChecked247]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw247)
private theorem checked247 :
    4 * codeD code247 < (Fintype.card code247.Vertex - 6) * codeC code247 :=
  MostafaFinal.strict_of_compact code247 adj247 witness247 scaled247 2
    adjChecked247.symm bfs247 scores247 margin247

private theorem key247 : MostafaFinal.ScoresOn 3 [[35, 289, 289, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code247 [35, 289, 289, 290] (Eq.refl [35, 289, 289, 290]) (by decide) (by decide +kernel) checked247


private def code248 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 0, 1, 2].get⟩
private def adj248 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 6, 7, 9], [3, 7], [2, 4], [4, 5], [2, 9], [4, 8]]
private def witness248 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (2, 2), (4, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled248 : Vector Nat 10 := #v[0, 16, 8, 28, 43, 36, 0, 40, 1, 6]
private theorem bfs248 : bfsCheck 10 (adjData adj248) (witnessData witness248) = true := Eq.refl true
private theorem scores248 : scoresCheck 10 2 (witnessData witness248) scaled248.toList = true := Eq.refl true
private theorem margin248 : marginCheck 10 (adjData adj248) scaled248.toList = true := Eq.refl true
private def vertices248 : Vector code248.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩]
private def edges248 : List (code248.Vertex × code248.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code248.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code248.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code248.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inl 2)]
private theorem increasing248 : MostafaCompact.increasing (vertices248.toList.map (vertexKey code248)) = true := Eq.refl true
private theorem verticesChecked248 : (letI := codeOrder code248; vertexVector code248.Vertex) = vertices248 :=
  vertexVector_of_increasing code248 vertices248 increasing248
private theorem edgesChecked248 : ((orderedEdges code248) == edges248) = true := Eq.refl true
private theorem adjRaw248 : ((predecessorsFrom code248 vertices248 edges248).toList == adj248.toList) = true := Eq.refl true
private theorem adjChecked248 : (letI := codeOrder code248; indexedPredecessors code248.graph) = adj248 := by
  rw [← predecessorsFrom_eq, verticesChecked248, beq_iff_eq.mp edgesChecked248]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw248)
private theorem checked248 :
    4 * codeD code248 < (Fintype.card code248.Vertex - 6) * codeC code248 :=
  MostafaFinal.strict_of_compact code248 adj248 witness248 scaled248 2
    adjChecked248.symm bfs248 scores248 margin248

private theorem key248 : MostafaFinal.ScoresOn 3 [[36, 288, 289, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code248 [36, 288, 289, 290] (Eq.refl [36, 288, 289, 290]) (by decide) (by decide +kernel) checked248


private def code249 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 1, 1, 1].get⟩
private def adj249 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 8, 9], [2, 4], [3, 8], [2, 4], [4, 6], [2, 4]]
private def witness249 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (7, 3), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 3), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (5, 1)], #v[(7, 3), (6, 3), (0, 1), (5, 3), (2, 3), (1, 1), (4, 3), (1, 1), (3, 3), (1, 1)], #v[(2, 1), (1, 1), (5, 3), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 3), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (2, 2)], #v[(3, 1), (2, 1), (4, 3), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(4, 1), (3, 1), (3, 3), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (2, 2), (2, 1), (0, 1)]]
private def scaled249 : Vector Nat 10 := #v[0, 48, 9, 84, 129, 12, 108, 12, 120, 12]
private theorem bfs249 : bfsCheck 10 (adjData adj249) (witnessData witness249) = true := Eq.refl true
private theorem scores249 : scoresCheck 10 6 (witnessData witness249) scaled249.toList = true := Eq.refl true
private theorem margin249 : marginCheck 10 (adjData adj249) scaled249.toList = true := Eq.refl true
private def vertices249 : Vector code249.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code249.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code249.extra 3))⟩]
private def edges249 : List (code249.Vertex × code249.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code249.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code249.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code249.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code249.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code249.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code249.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code249.extra 3))⟩, Sum.inl 2)]
private theorem increasing249 : MostafaCompact.increasing (vertices249.toList.map (vertexKey code249)) = true := Eq.refl true
private theorem verticesChecked249 : (letI := codeOrder code249; vertexVector code249.Vertex) = vertices249 :=
  vertexVector_of_increasing code249 vertices249 increasing249
private theorem edgesChecked249 : ((orderedEdges code249) == edges249) = true := Eq.refl true
private theorem adjRaw249 : ((predecessorsFrom code249 vertices249 edges249).toList == adj249.toList) = true := Eq.refl true
private theorem adjChecked249 : (letI := codeOrder code249; indexedPredecessors code249.graph) = adj249 := by
  rw [← predecessorsFrom_eq, verticesChecked249, beq_iff_eq.mp edgesChecked249]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw249)
private theorem checked249 :
    4 * codeD code249 < (Fintype.card code249.Vertex - 6) * codeC code249 :=
  MostafaFinal.strict_of_compact code249 adj249 witness249 scaled249 6
    adjChecked249.symm bfs249 scores249 margin249

private theorem key249 : MostafaFinal.ScoresOn 3 [[36, 289, 289, 289]] :=
  MostafaFinal.scoresOn_singleton_of_serial code249 [36, 289, 289, 289] (Eq.refl [36, 289, 289, 289]) (by decide) (by decide +kernel) checked249

def keys : List (List ℕ) := [[32, 290, 290, 291],
  [33, 288, 289, 293],
  [33, 288, 290, 292],
  [33, 288, 291, 291],
  [33, 289, 289, 292],
  [33, 289, 290, 291],
  [33, 290, 290, 290],
  [34, 288, 289, 292],
  [34, 288, 290, 291],
  [34, 289, 289, 291],
  [34, 289, 290, 290],
  [35, 288, 289, 291],
  [35, 288, 290, 290],
  [35, 289, 289, 290],
  [36, 288, 289, 290],
  [36, 289, 289, 289]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key234, MostafaFinal.scoresOn_append.mpr
        ⟨key235, MostafaFinal.scoresOn_append.mpr
          ⟨key236, MostafaFinal.scoresOn_append.mpr
            ⟨key237, MostafaFinal.scoresOn_append.mpr
              ⟨key238, MostafaFinal.scoresOn_append.mpr
                ⟨key239, MostafaFinal.scoresOn_append.mpr
                  ⟨key240, MostafaFinal.scoresOn_append.mpr
                    ⟨key241, MostafaFinal.scoresOn_append.mpr
                      ⟨key242, MostafaFinal.scoresOn_append.mpr
                        ⟨key243, MostafaFinal.scoresOn_append.mpr
                          ⟨key244, MostafaFinal.scoresOn_append.mpr
                            ⟨key245, MostafaFinal.scoresOn_append.mpr
                              ⟨key246, MostafaFinal.scoresOn_append.mpr
                                ⟨key247, MostafaFinal.scoresOn_append.mpr
                                  ⟨key248, key249⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At234N16
