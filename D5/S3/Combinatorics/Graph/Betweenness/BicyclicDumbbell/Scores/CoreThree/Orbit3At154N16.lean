/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At154N16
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
namespace Orbit3At154N16

private def code154 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 1, 2].get⟩
private def adj154 : Vector (List (Fin 10)) 10 := #v[[2], [3, 6, 7], [0, 6, 8, 9], [1, 4], [3, 5], [4, 7], [1, 2], [1, 5], [2, 9], [2, 8]]
private def witness154 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (5, 1)], #v[(5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1)]]
private def scaled154 : Vector Nat 10 := #v[0, 21, 20, 6, 1, 1, 20, 6, 0, 0]
private theorem bfs154 : bfsCheck 10 (adjData adj154) (witnessData witness154) = true := Eq.refl true
private theorem scores154 : scoresCheck 10 1 (witnessData witness154) scaled154.toList = true := Eq.refl true
private theorem margin154 : marginCheck 10 (adjData adj154) scaled154.toList = true := Eq.refl true
private def vertices154 : Vector code154.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩]
private def edges154 : List (code154.Vertex × code154.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code154.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code154.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code154.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inl 2)]
private theorem increasing154 : MostafaCompact.increasing (vertices154.toList.map (vertexKey code154)) = true := Eq.refl true
private theorem verticesChecked154 : (letI := codeOrder code154; vertexVector code154.Vertex) = vertices154 :=
  vertexVector_of_increasing code154 vertices154 increasing154
private theorem edgesChecked154 : ((orderedEdges code154) == edges154) = true := Eq.refl true
private theorem adjRaw154 : ((predecessorsFrom code154 vertices154 edges154).toList == adj154.toList) = true := Eq.refl true
private theorem adjChecked154 : (letI := codeOrder code154; indexedPredecessors code154.graph) = adj154 := by
  rw [← predecessorsFrom_eq, verticesChecked154, beq_iff_eq.mp edgesChecked154]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw154)
private theorem checked154 :
    4 * codeD code154 < (Fintype.card code154.Vertex - 6) * codeC code154 :=
  MostafaFinal.strict_of_compact code154 adj154 witness154 scaled154 1
    adjChecked154.symm bfs154 scores154 margin154

private theorem key154 : MostafaFinal.ScoresOn 3 [[32, 276, 289, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code154 [32, 276, 289, 546] (Eq.refl [32, 276, 289, 546]) (by decide) (by decide +kernel) checked154


private def code155 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 5, 0, 2].get⟩
private def adj155 : Vector (List (Fin 10)) 10 := #v[[2], [2, 3, 9], [0, 1, 7, 8], [1, 4], [3, 5], [4, 6], [5, 9], [2, 8], [2, 7], [1, 6]]
private def witness155 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 2)], #v[(5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (5, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1)]]
private def scaled155 : Vector Nat 10 := #v[0, 44, 40, 16, 8, 4, 8, 0, 0, 16]
private theorem bfs155 : bfsCheck 10 (adjData adj155) (witnessData witness155) = true := Eq.refl true
private theorem scores155 : scoresCheck 10 2 (witnessData witness155) scaled155.toList = true := Eq.refl true
private theorem margin155 : marginCheck 10 (adjData adj155) scaled155.toList = true := Eq.refl true
private def vertices155 : Vector code155.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code155.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code155.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code155.extra 1))⟩]
private def edges155 : List (code155.Vertex × code155.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code155.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code155.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code155.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code155.extra 3))⟩, Sum.inl 2)]
private theorem increasing155 : MostafaCompact.increasing (vertices155.toList.map (vertexKey code155)) = true := Eq.refl true
private theorem verticesChecked155 : (letI := codeOrder code155; vertexVector code155.Vertex) = vertices155 :=
  vertexVector_of_increasing code155 vertices155 increasing155
private theorem edgesChecked155 : ((orderedEdges code155) == edges155) = true := Eq.refl true
private theorem adjRaw155 : ((predecessorsFrom code155 vertices155 edges155).toList == adj155.toList) = true := Eq.refl true
private theorem adjChecked155 : (letI := codeOrder code155; indexedPredecessors code155.graph) = adj155 := by
  rw [← predecessorsFrom_eq, verticesChecked155, beq_iff_eq.mp edgesChecked155]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw155)
private theorem checked155 :
    4 * codeD code155 < (Fintype.card code155.Vertex - 6) * codeC code155 :=
  MostafaFinal.strict_of_compact code155 adj155 witness155 scaled155 2
    adjChecked155.symm bfs155 scores155 margin155

private theorem key155 : MostafaFinal.ScoresOn 3 [[32, 277, 288, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code155 [32, 277, 288, 546] (Eq.refl [32, 277, 288, 546]) (by decide) (by decide +kernel) checked155


private def code156 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 2, 0, 4].get⟩
private def adj156 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2, 6, 9], [2, 5], [2, 4], [3, 7], [6, 8], [7, 9], [3, 8]]
private def witness156 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled156 : Vector Nat 10 := #v[0, 8, 14, 27, 0, 0, 6, 1, 1, 6]
private theorem bfs156 : bfsCheck 10 (adjData adj156) (witnessData witness156) = true := Eq.refl true
private theorem scores156 : scoresCheck 10 1 (witnessData witness156) scaled156.toList = true := Eq.refl true
private theorem margin156 : marginCheck 10 (adjData adj156) scaled156.toList = true := Eq.refl true
private def vertices156 : Vector code156.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code156.extra 3))⟩]
private def edges156 : List (code156.Vertex × code156.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code156.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code156.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code156.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code156.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inl 2)]
private theorem increasing156 : MostafaCompact.increasing (vertices156.toList.map (vertexKey code156)) = true := Eq.refl true
private theorem verticesChecked156 : (letI := codeOrder code156; vertexVector code156.Vertex) = vertices156 :=
  vertexVector_of_increasing code156 vertices156 increasing156
private theorem edgesChecked156 : ((orderedEdges code156) == edges156) = true := Eq.refl true
private theorem adjRaw156 : ((predecessorsFrom code156 vertices156 edges156).toList == adj156.toList) = true := Eq.refl true
private theorem adjChecked156 : (letI := codeOrder code156; indexedPredecessors code156.graph) = adj156 := by
  rw [← predecessorsFrom_eq, verticesChecked156, beq_iff_eq.mp edgesChecked156]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw156)
private theorem checked156 :
    4 * codeD code156 < (Fintype.card code156.Vertex - 6) * codeC code156 :=
  MostafaFinal.strict_of_compact code156 adj156 witness156 scaled156 1
    adjChecked156.symm bfs156 scores156 margin156

private theorem key156 : MostafaFinal.ScoresOn 3 [[33, 274, 288, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code156 [33, 274, 288, 548] (Eq.refl [33, 274, 288, 548]) (by decide) (by decide +kernel) checked156


private def code157 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 2, 1, 3].get⟩
private def adj157 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 6, 7, 9], [2, 5], [2, 4], [2, 3], [3, 8], [7, 9], [3, 8]]
private def witness157 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (4, 2), (2, 2), (5, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled157 : Vector Nat 10 := #v[0, 16, 28, 53, 0, 0, 36, 7, 1, 7]
private theorem bfs157 : bfsCheck 10 (adjData adj157) (witnessData witness157) = true := Eq.refl true
private theorem scores157 : scoresCheck 10 2 (witnessData witness157) scaled157.toList = true := Eq.refl true
private theorem margin157 : marginCheck 10 (adjData adj157) scaled157.toList = true := Eq.refl true
private def vertices157 : Vector code157.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code157.extra 3))⟩]
private def edges157 : List (code157.Vertex × code157.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code157.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inl 2)]
private theorem increasing157 : MostafaCompact.increasing (vertices157.toList.map (vertexKey code157)) = true := Eq.refl true
private theorem verticesChecked157 : (letI := codeOrder code157; vertexVector code157.Vertex) = vertices157 :=
  vertexVector_of_increasing code157 vertices157 increasing157
private theorem edgesChecked157 : ((orderedEdges code157) == edges157) = true := Eq.refl true
private theorem adjRaw157 : ((predecessorsFrom code157 vertices157 edges157).toList == adj157.toList) = true := Eq.refl true
private theorem adjChecked157 : (letI := codeOrder code157; indexedPredecessors code157.graph) = adj157 := by
  rw [← predecessorsFrom_eq, verticesChecked157, beq_iff_eq.mp edgesChecked157]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw157)
private theorem checked157 :
    4 * codeD code157 < (Fintype.card code157.Vertex - 6) * codeC code157 :=
  MostafaFinal.strict_of_compact code157 adj157 witness157 scaled157 2
    adjChecked157.symm bfs157 scores157 margin157

private theorem key157 : MostafaFinal.ScoresOn 3 [[33, 274, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code157 [33, 274, 289, 547] (Eq.refl [33, 274, 289, 547]) (by decide) (by decide +kernel) checked157


private def code158 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 0, 3].get⟩
private def adj158 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 7, 9], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [3, 8]]
private def witness158 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (5, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled158 : Vector Nat 10 := #v[0, 32, 74, 106, 14, 2, 14, 14, 2, 14]
private theorem bfs158 : bfsCheck 10 (adjData adj158) (witnessData witness158) = true := Eq.refl true
private theorem scores158 : scoresCheck 10 4 (witnessData witness158) scaled158.toList = true := Eq.refl true
private theorem margin158 : marginCheck 10 (adjData adj158) scaled158.toList = true := Eq.refl true
private def vertices158 : Vector code158.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code158.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code158.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code158.extra 3))⟩]
private def edges158 : List (code158.Vertex × code158.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code158.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code158.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code158.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code158.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code158.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code158.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code158.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code158.extra 3))⟩, Sum.inl 2)]
private theorem increasing158 : MostafaCompact.increasing (vertices158.toList.map (vertexKey code158)) = true := Eq.refl true
private theorem verticesChecked158 : (letI := codeOrder code158; vertexVector code158.Vertex) = vertices158 :=
  vertexVector_of_increasing code158 vertices158 increasing158
private theorem edgesChecked158 : ((orderedEdges code158) == edges158) = true := Eq.refl true
private theorem adjRaw158 : ((predecessorsFrom code158 vertices158 edges158).toList == adj158.toList) = true := Eq.refl true
private theorem adjChecked158 : (letI := codeOrder code158; indexedPredecessors code158.graph) = adj158 := by
  rw [← predecessorsFrom_eq, verticesChecked158, beq_iff_eq.mp edgesChecked158]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw158)
private theorem checked158 :
    4 * codeD code158 < (Fintype.card code158.Vertex - 6) * codeC code158 :=
  MostafaFinal.strict_of_compact code158 adj158 witness158 scaled158 4
    adjChecked158.symm bfs158 scores158 margin158

private theorem key158 : MostafaFinal.ScoresOn 3 [[33, 275, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code158 [33, 275, 288, 547] (Eq.refl [33, 275, 288, 547]) (by decide) (by decide +kernel) checked158


private def code159 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 1, 2].get⟩
private def adj159 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 7], [1, 7, 8, 9], [2, 5], [4, 6], [2, 5], [2, 3], [3, 9], [3, 8]]
private def witness159 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (4, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled159 : Vector Nat 10 := #v[0, 16, 37, 48, 7, 1, 7, 40, 0, 0]
private theorem bfs159 : bfsCheck 10 (adjData adj159) (witnessData witness159) = true := Eq.refl true
private theorem scores159 : scoresCheck 10 2 (witnessData witness159) scaled159.toList = true := Eq.refl true
private theorem margin159 : marginCheck 10 (adjData adj159) scaled159.toList = true := Eq.refl true
private def vertices159 : Vector code159.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code159.extra 3))⟩]
private def edges159 : List (code159.Vertex × code159.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code159.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code159.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code159.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inl 2)]
private theorem increasing159 : MostafaCompact.increasing (vertices159.toList.map (vertexKey code159)) = true := Eq.refl true
private theorem verticesChecked159 : (letI := codeOrder code159; vertexVector code159.Vertex) = vertices159 :=
  vertexVector_of_increasing code159 vertices159 increasing159
private theorem edgesChecked159 : ((orderedEdges code159) == edges159) = true := Eq.refl true
private theorem adjRaw159 : ((predecessorsFrom code159 vertices159 edges159).toList == adj159.toList) = true := Eq.refl true
private theorem adjChecked159 : (letI := codeOrder code159; indexedPredecessors code159.graph) = adj159 := by
  rw [← predecessorsFrom_eq, verticesChecked159, beq_iff_eq.mp edgesChecked159]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw159)
private theorem checked159 :
    4 * codeD code159 < (Fintype.card code159.Vertex - 6) * codeC code159 :=
  MostafaFinal.strict_of_compact code159 adj159 witness159 scaled159 2
    adjChecked159.symm bfs159 scores159 margin159

private theorem key159 : MostafaFinal.ScoresOn 3 [[33, 275, 289, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code159 [33, 275, 289, 546] (Eq.refl [33, 275, 289, 546]) (by decide) (by decide +kernel) checked159


private def code160 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 4, 0, 2].get⟩
private def adj160 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 8, 9], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [3, 8]]
private def witness160 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]
private def scaled160 : Vector Nat 10 := #v[0, 8, 21, 24, 6, 1, 1, 6, 0, 0]
private theorem bfs160 : bfsCheck 10 (adjData adj160) (witnessData witness160) = true := Eq.refl true
private theorem scores160 : scoresCheck 10 1 (witnessData witness160) scaled160.toList = true := Eq.refl true
private theorem margin160 : marginCheck 10 (adjData adj160) scaled160.toList = true := Eq.refl true
private def vertices160 : Vector code160.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code160.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code160.extra 3))⟩]
private def edges160 : List (code160.Vertex × code160.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code160.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code160.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code160.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code160.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code160.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code160.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code160.extra 3))⟩, Sum.inl 2)]
private theorem increasing160 : MostafaCompact.increasing (vertices160.toList.map (vertexKey code160)) = true := Eq.refl true
private theorem verticesChecked160 : (letI := codeOrder code160; vertexVector code160.Vertex) = vertices160 :=
  vertexVector_of_increasing code160 vertices160 increasing160
private theorem edgesChecked160 : ((orderedEdges code160) == edges160) = true := Eq.refl true
private theorem adjRaw160 : ((predecessorsFrom code160 vertices160 edges160).toList == adj160.toList) = true := Eq.refl true
private theorem adjChecked160 : (letI := codeOrder code160; indexedPredecessors code160.graph) = adj160 := by
  rw [← predecessorsFrom_eq, verticesChecked160, beq_iff_eq.mp edgesChecked160]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw160)
private theorem checked160 :
    4 * codeD code160 < (Fintype.card code160.Vertex - 6) * codeC code160 :=
  MostafaFinal.strict_of_compact code160 adj160 witness160 scaled160 1
    adjChecked160.symm bfs160 scores160 margin160

private theorem key160 : MostafaFinal.ScoresOn 3 [[33, 276, 288, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code160 [33, 276, 288, 546] (Eq.refl [33, 276, 288, 546]) (by decide) (by decide +kernel) checked160


private def code161 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 2, 0, 3].get⟩
private def adj161 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 4], [2, 3, 7, 9], [2, 6], [2, 5], [4, 8], [7, 9], [4, 8]]
private def witness161 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled161 : Vector Nat 10 := #v[0, 16, 28, 28, 55, 0, 0, 7, 1, 7]
private theorem bfs161 : bfsCheck 10 (adjData adj161) (witnessData witness161) = true := Eq.refl true
private theorem scores161 : scoresCheck 10 2 (witnessData witness161) scaled161.toList = true := Eq.refl true
private theorem margin161 : marginCheck 10 (adjData adj161) scaled161.toList = true := Eq.refl true
private def vertices161 : Vector code161.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code161.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code161.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code161.extra 3))⟩]
private def edges161 : List (code161.Vertex × code161.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code161.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code161.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code161.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code161.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code161.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code161.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code161.extra 3))⟩, Sum.inl 2)]
private theorem increasing161 : MostafaCompact.increasing (vertices161.toList.map (vertexKey code161)) = true := Eq.refl true
private theorem verticesChecked161 : (letI := codeOrder code161; vertexVector code161.Vertex) = vertices161 :=
  vertexVector_of_increasing code161 vertices161 increasing161
private theorem edgesChecked161 : ((orderedEdges code161) == edges161) = true := Eq.refl true
private theorem adjRaw161 : ((predecessorsFrom code161 vertices161 edges161).toList == adj161.toList) = true := Eq.refl true
private theorem adjChecked161 : (letI := codeOrder code161; indexedPredecessors code161.graph) = adj161 := by
  rw [← predecessorsFrom_eq, verticesChecked161, beq_iff_eq.mp edgesChecked161]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw161)
private theorem checked161 :
    4 * codeD code161 < (Fintype.card code161.Vertex - 6) * codeC code161 :=
  MostafaFinal.strict_of_compact code161 adj161 witness161 scaled161 2
    adjChecked161.symm bfs161 scores161 margin161

private theorem key161 : MostafaFinal.ScoresOn 3 [[34, 274, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code161 [34, 274, 288, 547] (Eq.refl [34, 274, 288, 547]) (by decide) (by decide +kernel) checked161


private def code162 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 0, 2].get⟩
private def adj162 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 8, 9], [2, 6], [5, 7], [2, 6], [4, 9], [4, 8]]
private def witness162 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]
private def scaled162 : Vector Nat 10 := #v[0, 16, 37, 28, 52, 7, 1, 7, 0, 0]
private theorem bfs162 : bfsCheck 10 (adjData adj162) (witnessData witness162) = true := Eq.refl true
private theorem scores162 : scoresCheck 10 2 (witnessData witness162) scaled162.toList = true := Eq.refl true
private theorem margin162 : marginCheck 10 (adjData adj162) scaled162.toList = true := Eq.refl true
private def vertices162 : Vector code162.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code162.extra 3))⟩]
private def edges162 : List (code162.Vertex × code162.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code162.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code162.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inl 2)]
private theorem increasing162 : MostafaCompact.increasing (vertices162.toList.map (vertexKey code162)) = true := Eq.refl true
private theorem verticesChecked162 : (letI := codeOrder code162; vertexVector code162.Vertex) = vertices162 :=
  vertexVector_of_increasing code162 vertices162 increasing162
private theorem edgesChecked162 : ((orderedEdges code162) == edges162) = true := Eq.refl true
private theorem adjRaw162 : ((predecessorsFrom code162 vertices162 edges162).toList == adj162.toList) = true := Eq.refl true
private theorem adjChecked162 : (letI := codeOrder code162; indexedPredecessors code162.graph) = adj162 := by
  rw [← predecessorsFrom_eq, verticesChecked162, beq_iff_eq.mp edgesChecked162]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw162)
private theorem checked162 :
    4 * codeD code162 < (Fintype.card code162.Vertex - 6) * codeC code162 :=
  MostafaFinal.strict_of_compact code162 adj162 witness162 scaled162 2
    adjChecked162.symm bfs162 scores162 margin162

private theorem key162 : MostafaFinal.ScoresOn 3 [[34, 275, 288, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code162 [34, 275, 288, 546] (Eq.refl [34, 275, 288, 546]) (by decide) (by decide +kernel) checked162


private def code163 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 0, 5].get⟩
private def adj163 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 5], [0, 1, 6, 10], [1, 4], [3, 5], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [2, 9]]
private def witness163 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (4, 2), (3, 2), (5, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled163 : Vector Nat 11 := #v[0, 86, 124, 16, 2, 16, 38, 18, 8, 18, 38]
private theorem bfs163 : bfsCheck 11 (adjData adj163) (witnessData witness163) = true := Eq.refl true
private theorem scores163 : scoresCheck 11 4 (witnessData witness163) scaled163.toList = true := Eq.refl true
private theorem margin163 : marginCheck 11 (adjData adj163) scaled163.toList = true := Eq.refl true
private def vertices163 : Vector code163.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code163.extra 3))⟩]
private def edges163 : List (code163.Vertex × code163.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code163.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code163.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code163.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code163.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code163.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inl 2)]
private theorem increasing163 : MostafaCompact.increasing (vertices163.toList.map (vertexKey code163)) = true := Eq.refl true
private theorem verticesChecked163 : (letI := codeOrder code163; vertexVector code163.Vertex) = vertices163 :=
  vertexVector_of_increasing code163 vertices163 increasing163
private theorem edgesChecked163 : ((orderedEdges code163) == edges163) = true := Eq.refl true
private theorem adjRaw163 : ((predecessorsFrom code163 vertices163 edges163).toList == adj163.toList) = true := Eq.refl true
private theorem adjChecked163 : (letI := codeOrder code163; indexedPredecessors code163.graph) = adj163 := by
  rw [← predecessorsFrom_eq, verticesChecked163, beq_iff_eq.mp edgesChecked163]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw163)
private theorem checked163 :
    4 * codeD code163 < (Fintype.card code163.Vertex - 6) * codeC code163 :=
  MostafaFinal.strict_of_compact code163 adj163 witness163 scaled163 4
    adjChecked163.symm bfs163 scores163 margin163

private theorem key163 : MostafaFinal.ScoresOn 3 [[32, 275, 288, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code163 [32, 275, 288, 549] (Eq.refl [32, 275, 288, 549]) (by decide) (by decide +kernel) checked163


private def code164 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 1, 4].get⟩
private def adj164 : Vector (List (Fin 11)) 11 := #v[[2], [3, 5, 6], [0, 6, 7, 10], [1, 4], [3, 5], [1, 4], [1, 2], [2, 8], [7, 9], [8, 10], [2, 9]]
private def witness164 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled164 : Vector Nat 11 := #v[0, 43, 60, 8, 1, 8, 48, 14, 2, 2, 14]
private theorem bfs164 : bfsCheck 11 (adjData adj164) (witnessData witness164) = true := Eq.refl true
private theorem scores164 : scoresCheck 11 2 (witnessData witness164) scaled164.toList = true := Eq.refl true
private theorem margin164 : marginCheck 11 (adjData adj164) scaled164.toList = true := Eq.refl true
private def vertices164 : Vector code164.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code164.extra 3))⟩]
private def edges164 : List (code164.Vertex × code164.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code164.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code164.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code164.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code164.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code164.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code164.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code164.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inl 2)]
private theorem increasing164 : MostafaCompact.increasing (vertices164.toList.map (vertexKey code164)) = true := Eq.refl true
private theorem verticesChecked164 : (letI := codeOrder code164; vertexVector code164.Vertex) = vertices164 :=
  vertexVector_of_increasing code164 vertices164 increasing164
private theorem edgesChecked164 : ((orderedEdges code164) == edges164) = true := Eq.refl true
private theorem adjRaw164 : ((predecessorsFrom code164 vertices164 edges164).toList == adj164.toList) = true := Eq.refl true
private theorem adjChecked164 : (letI := codeOrder code164; indexedPredecessors code164.graph) = adj164 := by
  rw [← predecessorsFrom_eq, verticesChecked164, beq_iff_eq.mp edgesChecked164]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw164)
private theorem checked164 :
    4 * codeD code164 < (Fintype.card code164.Vertex - 6) * codeC code164 :=
  MostafaFinal.strict_of_compact code164 adj164 witness164 scaled164 2
    adjChecked164.symm bfs164 scores164 margin164

private theorem key164 : MostafaFinal.ScoresOn 3 [[32, 275, 289, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code164 [32, 275, 289, 548] (Eq.refl [32, 275, 289, 548]) (by decide) (by decide +kernel) checked164


private def code165 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 2, 3].get⟩
private def adj165 : Vector (List (Fin 11)) 11 := #v[[2], [3, 5, 6], [0, 7, 8, 10], [1, 4], [3, 5], [1, 4], [1, 7], [2, 6], [2, 9], [8, 10], [2, 9]]
private def witness165 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (5, 2), (2, 2), (6, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled165 : Vector Nat 11 := #v[0, 86, 110, 16, 2, 16, 96, 100, 16, 2, 16]
private theorem bfs165 : bfsCheck 11 (adjData adj165) (witnessData witness165) = true := Eq.refl true
private theorem scores165 : scoresCheck 11 4 (witnessData witness165) scaled165.toList = true := Eq.refl true
private theorem margin165 : marginCheck 11 (adjData adj165) scaled165.toList = true := Eq.refl true
private def vertices165 : Vector code165.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code165.extra 3))⟩]
private def edges165 : List (code165.Vertex × code165.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code165.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code165.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code165.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code165.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code165.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inl 2)]
private theorem increasing165 : MostafaCompact.increasing (vertices165.toList.map (vertexKey code165)) = true := Eq.refl true
private theorem verticesChecked165 : (letI := codeOrder code165; vertexVector code165.Vertex) = vertices165 :=
  vertexVector_of_increasing code165 vertices165 increasing165
private theorem edgesChecked165 : ((orderedEdges code165) == edges165) = true := Eq.refl true
private theorem adjRaw165 : ((predecessorsFrom code165 vertices165 edges165).toList == adj165.toList) = true := Eq.refl true
private theorem adjChecked165 : (letI := codeOrder code165; indexedPredecessors code165.graph) = adj165 := by
  rw [← predecessorsFrom_eq, verticesChecked165, beq_iff_eq.mp edgesChecked165]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw165)
private theorem checked165 :
    4 * codeD code165 < (Fintype.card code165.Vertex - 6) * codeC code165 :=
  MostafaFinal.strict_of_compact code165 adj165 witness165 scaled165 4
    adjChecked165.symm bfs165 scores165 margin165

private theorem key165 : MostafaFinal.ScoresOn 3 [[32, 275, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code165 [32, 275, 290, 547] (Eq.refl [32, 275, 290, 547]) (by decide) (by decide +kernel) checked165


private def code166 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 0, 4].get⟩
private def adj166 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 6], [0, 1, 7, 10], [1, 4], [3, 5], [4, 6], [1, 5], [2, 8], [7, 9], [8, 10], [2, 9]]
private def witness166 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled166 : Vector Nat 11 := #v[0, 25, 30, 7, 1, 1, 7, 7, 1, 1, 7]
private theorem bfs166 : bfsCheck 11 (adjData adj166) (witnessData witness166) = true := Eq.refl true
private theorem scores166 : scoresCheck 11 1 (witnessData witness166) scaled166.toList = true := Eq.refl true
private theorem margin166 : marginCheck 11 (adjData adj166) scaled166.toList = true := Eq.refl true
private def vertices166 : Vector code166.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code166.extra 3))⟩]
private def edges166 : List (code166.Vertex × code166.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code166.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code166.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code166.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code166.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inl 2)]
private theorem increasing166 : MostafaCompact.increasing (vertices166.toList.map (vertexKey code166)) = true := Eq.refl true
private theorem verticesChecked166 : (letI := codeOrder code166; vertexVector code166.Vertex) = vertices166 :=
  vertexVector_of_increasing code166 vertices166 increasing166
private theorem edgesChecked166 : ((orderedEdges code166) == edges166) = true := Eq.refl true
private theorem adjRaw166 : ((predecessorsFrom code166 vertices166 edges166).toList == adj166.toList) = true := Eq.refl true
private theorem adjChecked166 : (letI := codeOrder code166; indexedPredecessors code166.graph) = adj166 := by
  rw [← predecessorsFrom_eq, verticesChecked166, beq_iff_eq.mp edgesChecked166]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw166)
private theorem checked166 :
    4 * codeD code166 < (Fintype.card code166.Vertex - 6) * codeC code166 :=
  MostafaFinal.strict_of_compact code166 adj166 witness166 scaled166 1
    adjChecked166.symm bfs166 scores166 margin166

private theorem key166 : MostafaFinal.ScoresOn 3 [[32, 276, 288, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code166 [32, 276, 288, 548] (Eq.refl [32, 276, 288, 548]) (by decide) (by decide +kernel) checked166


private def code167 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 1, 3].get⟩
private def adj167 : Vector (List (Fin 11)) 11 := #v[[2], [3, 6, 7], [0, 6, 8, 10], [1, 4], [3, 5], [4, 7], [1, 2], [1, 5], [2, 9], [8, 10], [2, 9]]
private def witness167 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (4, 2), (2, 2), (5, 2), (6, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled167 : Vector Nat 11 := #v[0, 50, 55, 14, 2, 2, 50, 14, 8, 1, 8]
private theorem bfs167 : bfsCheck 11 (adjData adj167) (witnessData witness167) = true := Eq.refl true
private theorem scores167 : scoresCheck 11 2 (witnessData witness167) scaled167.toList = true := Eq.refl true
private theorem margin167 : marginCheck 11 (adjData adj167) scaled167.toList = true := Eq.refl true
private def vertices167 : Vector code167.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code167.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code167.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code167.extra 3))⟩]
private def edges167 : List (code167.Vertex × code167.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code167.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code167.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code167.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code167.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code167.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code167.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code167.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code167.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code167.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code167.extra 3))⟩, Sum.inl 2)]
private theorem increasing167 : MostafaCompact.increasing (vertices167.toList.map (vertexKey code167)) = true := Eq.refl true
private theorem verticesChecked167 : (letI := codeOrder code167; vertexVector code167.Vertex) = vertices167 :=
  vertexVector_of_increasing code167 vertices167 increasing167
private theorem edgesChecked167 : ((orderedEdges code167) == edges167) = true := Eq.refl true
private theorem adjRaw167 : ((predecessorsFrom code167 vertices167 edges167).toList == adj167.toList) = true := Eq.refl true
private theorem adjChecked167 : (letI := codeOrder code167; indexedPredecessors code167.graph) = adj167 := by
  rw [← predecessorsFrom_eq, verticesChecked167, beq_iff_eq.mp edgesChecked167]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw167)
private theorem checked167 :
    4 * codeD code167 < (Fintype.card code167.Vertex - 6) * codeC code167 :=
  MostafaFinal.strict_of_compact code167 adj167 witness167 scaled167 2
    adjChecked167.symm bfs167 scores167 margin167

private theorem key167 : MostafaFinal.ScoresOn 3 [[32, 276, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code167 [32, 276, 289, 547] (Eq.refl [32, 276, 289, 547]) (by decide) (by decide +kernel) checked167


private def code168 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 5, 0, 3].get⟩
private def adj168 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 10], [0, 1, 7, 9], [1, 4], [3, 5], [4, 6], [5, 10], [2, 8], [7, 9], [2, 8], [1, 6]]
private def witness168 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 2)], #v[(5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]
private def scaled168 : Vector Nat 11 := #v[0, 108, 110, 38, 18, 8, 18, 16, 2, 16, 38]
private theorem bfs168 : bfsCheck 11 (adjData adj168) (witnessData witness168) = true := Eq.refl true
private theorem scores168 : scoresCheck 11 4 (witnessData witness168) scaled168.toList = true := Eq.refl true
private theorem margin168 : marginCheck 11 (adjData adj168) scaled168.toList = true := Eq.refl true
private def vertices168 : Vector code168.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code168.extra 1))⟩]
private def edges168 : List (code168.Vertex × code168.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code168.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code168.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code168.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code168.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code168.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code168.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code168.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inl 2)]
private theorem increasing168 : MostafaCompact.increasing (vertices168.toList.map (vertexKey code168)) = true := Eq.refl true
private theorem verticesChecked168 : (letI := codeOrder code168; vertexVector code168.Vertex) = vertices168 :=
  vertexVector_of_increasing code168 vertices168 increasing168
private theorem edgesChecked168 : ((orderedEdges code168) == edges168) = true := Eq.refl true
private theorem adjRaw168 : ((predecessorsFrom code168 vertices168 edges168).toList == adj168.toList) = true := Eq.refl true
private theorem adjChecked168 : (letI := codeOrder code168; indexedPredecessors code168.graph) = adj168 := by
  rw [← predecessorsFrom_eq, verticesChecked168, beq_iff_eq.mp edgesChecked168]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw168)
private theorem checked168 :
    4 * codeD code168 < (Fintype.card code168.Vertex - 6) * codeC code168 :=
  MostafaFinal.strict_of_compact code168 adj168 witness168 scaled168 4
    adjChecked168.symm bfs168 scores168 margin168

private theorem key168 : MostafaFinal.ScoresOn 3 [[32, 277, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code168 [32, 277, 288, 547] (Eq.refl [32, 277, 288, 547]) (by decide) (by decide +kernel) checked168


private def code169 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 0, 4].get⟩
private def adj169 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 7, 10], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [3, 9]]
private def witness169 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled169 : Vector Nat 11 := #v[0, 18, 43, 66, 8, 1, 8, 14, 2, 2, 14]
private theorem bfs169 : bfsCheck 11 (adjData adj169) (witnessData witness169) = true := Eq.refl true
private theorem scores169 : scoresCheck 11 2 (witnessData witness169) scaled169.toList = true := Eq.refl true
private theorem margin169 : marginCheck 11 (adjData adj169) scaled169.toList = true := Eq.refl true
private def vertices169 : Vector code169.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code169.extra 3))⟩]
private def edges169 : List (code169.Vertex × code169.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code169.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code169.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code169.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code169.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code169.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code169.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code169.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inl 2)]
private theorem increasing169 : MostafaCompact.increasing (vertices169.toList.map (vertexKey code169)) = true := Eq.refl true
private theorem verticesChecked169 : (letI := codeOrder code169; vertexVector code169.Vertex) = vertices169 :=
  vertexVector_of_increasing code169 vertices169 increasing169
private theorem edgesChecked169 : ((orderedEdges code169) == edges169) = true := Eq.refl true
private theorem adjRaw169 : ((predecessorsFrom code169 vertices169 edges169).toList == adj169.toList) = true := Eq.refl true
private theorem adjChecked169 : (letI := codeOrder code169; indexedPredecessors code169.graph) = adj169 := by
  rw [← predecessorsFrom_eq, verticesChecked169, beq_iff_eq.mp edgesChecked169]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw169)
private theorem checked169 :
    4 * codeD code169 < (Fintype.card code169.Vertex - 6) * codeC code169 :=
  MostafaFinal.strict_of_compact code169 adj169 witness169 scaled169 2
    adjChecked169.symm bfs169 scores169 margin169

private theorem key169 : MostafaFinal.ScoresOn 3 [[33, 275, 288, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code169 [33, 275, 288, 548] (Eq.refl [33, 275, 288, 548]) (by decide) (by decide +kernel) checked169

def keys : List (List ℕ) := [[32, 276, 289, 546],
  [32, 277, 288, 546],
  [33, 274, 288, 548],
  [33, 274, 289, 547],
  [33, 275, 288, 547],
  [33, 275, 289, 546],
  [33, 276, 288, 546],
  [34, 274, 288, 547],
  [34, 275, 288, 546],
  [32, 275, 288, 549],
  [32, 275, 289, 548],
  [32, 275, 290, 547],
  [32, 276, 288, 548],
  [32, 276, 289, 547],
  [32, 277, 288, 547],
  [33, 275, 288, 548]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key154, MostafaFinal.scoresOn_append.mpr
        ⟨key155, MostafaFinal.scoresOn_append.mpr
          ⟨key156, MostafaFinal.scoresOn_append.mpr
            ⟨key157, MostafaFinal.scoresOn_append.mpr
              ⟨key158, MostafaFinal.scoresOn_append.mpr
                ⟨key159, MostafaFinal.scoresOn_append.mpr
                  ⟨key160, MostafaFinal.scoresOn_append.mpr
                    ⟨key161, MostafaFinal.scoresOn_append.mpr
                      ⟨key162, MostafaFinal.scoresOn_append.mpr
                        ⟨key163, MostafaFinal.scoresOn_append.mpr
                          ⟨key164, MostafaFinal.scoresOn_append.mpr
                            ⟨key165, MostafaFinal.scoresOn_append.mpr
                              ⟨key166, MostafaFinal.scoresOn_append.mpr
                                ⟨key167, MostafaFinal.scoresOn_append.mpr
                                  ⟨key168, key169⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At154N16
