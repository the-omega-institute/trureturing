/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At10N16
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
namespace Orbit3At10N16

private def code10 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 3, 2].get⟩
private def adj10 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [4, 7, 8, 9], [1, 4], [2, 3], [1, 6], [5, 7], [2, 6], [2, 9], [2, 8]]
private def witness10 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled10 : Vector Nat 10 := #v[0, 11, 17, 9, 10, 5, 6, 7, 0, 0]
private theorem bfs10 : bfsCheck 10 (adjData adj10) (witnessData witness10) = true := Eq.refl true
private theorem scores10 : scoresCheck 10 1 (witnessData witness10) scaled10.toList = true := Eq.refl true
private theorem margin10 : marginCheck 10 (adjData adj10) scaled10.toList = true := Eq.refl true
private def vertices10 : Vector code10.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code10.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code10.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code10.extra 3))⟩]
private def edges10 : List (code10.Vertex × code10.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code10.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code10.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code10.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code10.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code10.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code10.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code10.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code10.extra 3))⟩, Sum.inl 2)]
private theorem increasing10 : MostafaCompact.increasing (vertices10.toList.map (vertexKey code10)) = true := Eq.refl true
private theorem verticesChecked10 : (letI := codeOrder code10; vertexVector code10.Vertex) = vertices10 :=
  vertexVector_of_increasing code10 vertices10 increasing10
private theorem edgesChecked10 : ((orderedEdges code10) == edges10) = true := Eq.refl true
private theorem adjRaw10 : ((predecessorsFrom code10 vertices10 edges10).toList == adj10.toList) = true := Eq.refl true
private theorem adjChecked10 : (letI := codeOrder code10; indexedPredecessors code10.graph) = adj10 := by
  rw [← predecessorsFrom_eq, verticesChecked10, beq_iff_eq.mp edgesChecked10]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw10)
private theorem checked10 :
    4 * codeD code10 < (Fintype.card code10.Vertex - 6) * codeC code10 :=
  MostafaFinal.strict_of_compact code10 adj10 witness10 scaled10 1
    adjChecked10.symm bfs10 scores10 margin10

private theorem key10 : MostafaFinal.ScoresOn 3 [[16, 290, 291, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code10 [16, 290, 291, 546] (Eq.refl [16, 290, 291, 546]) (by decide) (by decide +kernel) checked10


private def code11 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 1, 5].get⟩
private def adj11 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5, 9], [2, 3], [3, 6], [5, 7], [6, 8], [7, 9], [3, 8]]
private def witness11 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled11 : Vector Nat 10 := #v[0, 16, 28, 44, 0, 16, 8, 4, 8, 16]
private theorem bfs11 : bfsCheck 10 (adjData adj11) (witnessData witness11) = true := Eq.refl true
private theorem scores11 : scoresCheck 10 2 (witnessData witness11) scaled11.toList = true := Eq.refl true
private theorem margin11 : marginCheck 10 (adjData adj11) scaled11.toList = true := Eq.refl true
private def vertices11 : Vector code11.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code11.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code11.extra 3))⟩]
private def edges11 : List (code11.Vertex × code11.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code11.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code11.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code11.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code11.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code11.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code11.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code11.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inl 2)]
private theorem increasing11 : MostafaCompact.increasing (vertices11.toList.map (vertexKey code11)) = true := Eq.refl true
private theorem verticesChecked11 : (letI := codeOrder code11; vertexVector code11.Vertex) = vertices11 :=
  vertexVector_of_increasing code11 vertices11 increasing11
private theorem edgesChecked11 : ((orderedEdges code11) == edges11) = true := Eq.refl true
private theorem adjRaw11 : ((predecessorsFrom code11 vertices11 edges11).toList == adj11.toList) = true := Eq.refl true
private theorem adjChecked11 : (letI := codeOrder code11; indexedPredecessors code11.graph) = adj11 := by
  rw [← predecessorsFrom_eq, verticesChecked11, beq_iff_eq.mp edgesChecked11]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw11)
private theorem checked11 :
    4 * codeD code11 < (Fintype.card code11.Vertex - 6) * codeC code11 :=
  MostafaFinal.strict_of_compact code11 adj11 witness11 scaled11 2
    adjChecked11.symm bfs11 scores11 margin11

private theorem key11 : MostafaFinal.ScoresOn 3 [[17, 288, 289, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code11 [17, 288, 289, 549] (Eq.refl [17, 288, 289, 549]) (by decide) (by decide +kernel) checked11


private def code12 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 2, 4].get⟩
private def adj12 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6, 9], [2, 5], [3, 4], [3, 7], [6, 8], [7, 9], [3, 8]]
private def witness12 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled12 : Vector Nat 10 := #v[0, 16, 33, 45, 3, 5, 12, 2, 2, 12]
private theorem bfs12 : bfsCheck 10 (adjData adj12) (witnessData witness12) = true := Eq.refl true
private theorem scores12 : scoresCheck 10 2 (witnessData witness12) scaled12.toList = true := Eq.refl true
private theorem margin12 : marginCheck 10 (adjData adj12) scaled12.toList = true := Eq.refl true
private def vertices12 : Vector code12.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code12.extra 3))⟩]
private def edges12 : List (code12.Vertex × code12.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code12.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code12.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code12.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code12.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code12.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inl 2)]
private theorem increasing12 : MostafaCompact.increasing (vertices12.toList.map (vertexKey code12)) = true := Eq.refl true
private theorem verticesChecked12 : (letI := codeOrder code12; vertexVector code12.Vertex) = vertices12 :=
  vertexVector_of_increasing code12 vertices12 increasing12
private theorem edgesChecked12 : ((orderedEdges code12) == edges12) = true := Eq.refl true
private theorem adjRaw12 : ((predecessorsFrom code12 vertices12 edges12).toList == adj12.toList) = true := Eq.refl true
private theorem adjChecked12 : (letI := codeOrder code12; indexedPredecessors code12.graph) = adj12 := by
  rw [← predecessorsFrom_eq, verticesChecked12, beq_iff_eq.mp edgesChecked12]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw12)
private theorem checked12 :
    4 * codeD code12 < (Fintype.card code12.Vertex - 6) * codeC code12 :=
  MostafaFinal.strict_of_compact code12 adj12 witness12 scaled12 2
    adjChecked12.symm bfs12 scores12 margin12

private theorem key12 : MostafaFinal.ScoresOn 3 [[17, 288, 290, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code12 [17, 288, 290, 548] (Eq.refl [17, 288, 290, 548]) (by decide) (by decide +kernel) checked12


private def code13 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 3, 3].get⟩
private def adj13 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 6, 7, 9], [2, 5], [4, 6], [3, 5], [3, 8], [7, 9], [3, 8]]
private def witness13 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled13 : Vector Nat 10 := #v[0, 16, 36, 43, 6, 2, 8, 7, 1, 7]
private theorem bfs13 : bfsCheck 10 (adjData adj13) (witnessData witness13) = true := Eq.refl true
private theorem scores13 : scoresCheck 10 2 (witnessData witness13) scaled13.toList = true := Eq.refl true
private theorem margin13 : marginCheck 10 (adjData adj13) scaled13.toList = true := Eq.refl true
private def vertices13 : Vector code13.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code13.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code13.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code13.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code13.extra 3))⟩]
private def edges13 : List (code13.Vertex × code13.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code13.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code13.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code13.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code13.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code13.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code13.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code13.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code13.extra 3))⟩, Sum.inl 2)]
private theorem increasing13 : MostafaCompact.increasing (vertices13.toList.map (vertexKey code13)) = true := Eq.refl true
private theorem verticesChecked13 : (letI := codeOrder code13; vertexVector code13.Vertex) = vertices13 :=
  vertexVector_of_increasing code13 vertices13 increasing13
private theorem edgesChecked13 : ((orderedEdges code13) == edges13) = true := Eq.refl true
private theorem adjRaw13 : ((predecessorsFrom code13 vertices13 edges13).toList == adj13.toList) = true := Eq.refl true
private theorem adjChecked13 : (letI := codeOrder code13; indexedPredecessors code13.graph) = adj13 := by
  rw [← predecessorsFrom_eq, verticesChecked13, beq_iff_eq.mp edgesChecked13]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw13)
private theorem checked13 :
    4 * codeD code13 < (Fintype.card code13.Vertex - 6) * codeC code13 :=
  MostafaFinal.strict_of_compact code13 adj13 witness13 scaled13 2
    adjChecked13.symm bfs13 scores13 margin13

private theorem key13 : MostafaFinal.ScoresOn 3 [[17, 288, 291, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code13 [17, 288, 291, 547] (Eq.refl [17, 288, 291, 547]) (by decide) (by decide +kernel) checked13


private def code14 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 4, 2].get⟩
private def adj14 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 7, 8, 9], [2, 5], [4, 6], [5, 7], [3, 6], [3, 9], [3, 8]]
private def witness14 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled14 : Vector Nat 10 := #v[0, 16, 38, 38, 12, 6, 6, 12, 0, 0]
private theorem bfs14 : bfsCheck 10 (adjData adj14) (witnessData witness14) = true := Eq.refl true
private theorem scores14 : scoresCheck 10 2 (witnessData witness14) scaled14.toList = true := Eq.refl true
private theorem margin14 : marginCheck 10 (adjData adj14) scaled14.toList = true := Eq.refl true
private def vertices14 : Vector code14.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code14.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code14.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code14.extra 3))⟩]
private def edges14 : List (code14.Vertex × code14.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code14.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code14.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code14.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code14.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code14.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code14.extra 3))⟩, Sum.inl 2)]
private theorem increasing14 : MostafaCompact.increasing (vertices14.toList.map (vertexKey code14)) = true := Eq.refl true
private theorem verticesChecked14 : (letI := codeOrder code14; vertexVector code14.Vertex) = vertices14 :=
  vertexVector_of_increasing code14 vertices14 increasing14
private theorem edgesChecked14 : ((orderedEdges code14) == edges14) = true := Eq.refl true
private theorem adjRaw14 : ((predecessorsFrom code14 vertices14 edges14).toList == adj14.toList) = true := Eq.refl true
private theorem adjChecked14 : (letI := codeOrder code14; indexedPredecessors code14.graph) = adj14 := by
  rw [← predecessorsFrom_eq, verticesChecked14, beq_iff_eq.mp edgesChecked14]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw14)
private theorem checked14 :
    4 * codeD code14 < (Fintype.card code14.Vertex - 6) * codeC code14 :=
  MostafaFinal.strict_of_compact code14 adj14 witness14 scaled14 2
    adjChecked14.symm bfs14 scores14 margin14

private theorem key14 : MostafaFinal.ScoresOn 3 [[17, 288, 292, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code14 [17, 288, 292, 546] (Eq.refl [17, 288, 292, 546]) (by decide) (by decide +kernel) checked14


private def code15 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 1, 4].get⟩
private def adj15 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 5], [4, 5, 6, 9], [2, 3], [2, 3], [3, 7], [6, 8], [7, 9], [3, 8]]
private def witness15 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled15 : Vector Nat 10 := #v[0, 16, 29, 43, 15, 15, 12, 2, 2, 12]
private theorem bfs15 : bfsCheck 10 (adjData adj15) (witnessData witness15) = true := Eq.refl true
private theorem scores15 : scoresCheck 10 2 (witnessData witness15) scaled15.toList = true := Eq.refl true
private theorem margin15 : marginCheck 10 (adjData adj15) scaled15.toList = true := Eq.refl true
private def vertices15 : Vector code15.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code15.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code15.extra 3))⟩]
private def edges15 : List (code15.Vertex × code15.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code15.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code15.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code15.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code15.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code15.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inl 2)]
private theorem increasing15 : MostafaCompact.increasing (vertices15.toList.map (vertexKey code15)) = true := Eq.refl true
private theorem verticesChecked15 : (letI := codeOrder code15; vertexVector code15.Vertex) = vertices15 :=
  vertexVector_of_increasing code15 vertices15 increasing15
private theorem edgesChecked15 : ((orderedEdges code15) == edges15) = true := Eq.refl true
private theorem adjRaw15 : ((predecessorsFrom code15 vertices15 edges15).toList == adj15.toList) = true := Eq.refl true
private theorem adjChecked15 : (letI := codeOrder code15; indexedPredecessors code15.graph) = adj15 := by
  rw [← predecessorsFrom_eq, verticesChecked15, beq_iff_eq.mp edgesChecked15]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw15)
private theorem checked15 :
    4 * codeD code15 < (Fintype.card code15.Vertex - 6) * codeC code15 :=
  MostafaFinal.strict_of_compact code15 adj15 witness15 scaled15 2
    adjChecked15.symm bfs15 scores15 margin15

private theorem key15 : MostafaFinal.ScoresOn 3 [[17, 289, 289, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code15 [17, 289, 289, 548] (Eq.refl [17, 289, 289, 548]) (by decide) (by decide +kernel) checked15


private def code16 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 2, 3].get⟩
private def adj16 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 5], [4, 6, 7, 9], [2, 3], [2, 6], [3, 5], [3, 8], [7, 9], [3, 8]]
private def witness16 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled16 : Vector Nat 10 := #v[0, 16, 30, 39, 24, 6, 8, 7, 1, 7]
private theorem bfs16 : bfsCheck 10 (adjData adj16) (witnessData witness16) = true := Eq.refl true
private theorem scores16 : scoresCheck 10 2 (witnessData witness16) scaled16.toList = true := Eq.refl true
private theorem margin16 : marginCheck 10 (adjData adj16) scaled16.toList = true := Eq.refl true
private def vertices16 : Vector code16.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code16.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code16.extra 3))⟩]
private def edges16 : List (code16.Vertex × code16.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code16.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code16.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code16.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code16.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inl 2)]
private theorem increasing16 : MostafaCompact.increasing (vertices16.toList.map (vertexKey code16)) = true := Eq.refl true
private theorem verticesChecked16 : (letI := codeOrder code16; vertexVector code16.Vertex) = vertices16 :=
  vertexVector_of_increasing code16 vertices16 increasing16
private theorem edgesChecked16 : ((orderedEdges code16) == edges16) = true := Eq.refl true
private theorem adjRaw16 : ((predecessorsFrom code16 vertices16 edges16).toList == adj16.toList) = true := Eq.refl true
private theorem adjChecked16 : (letI := codeOrder code16; indexedPredecessors code16.graph) = adj16 := by
  rw [← predecessorsFrom_eq, verticesChecked16, beq_iff_eq.mp edgesChecked16]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw16)
private theorem checked16 :
    4 * codeD code16 < (Fintype.card code16.Vertex - 6) * codeC code16 :=
  MostafaFinal.strict_of_compact code16 adj16 witness16 scaled16 2
    adjChecked16.symm bfs16 scores16 margin16

private theorem key16 : MostafaFinal.ScoresOn 3 [[17, 289, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code16 [17, 289, 290, 547] (Eq.refl [17, 289, 290, 547]) (by decide) (by decide +kernel) checked16


private def code17 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 3, 2].get⟩
private def adj17 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 5], [4, 7, 8, 9], [2, 3], [2, 6], [5, 7], [3, 6], [3, 9], [3, 8]]
private def witness17 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled17 : Vector Nat 10 := #v[0, 16, 34, 34, 24, 10, 8, 10, 0, 0]
private theorem bfs17 : bfsCheck 10 (adjData adj17) (witnessData witness17) = true := Eq.refl true
private theorem scores17 : scoresCheck 10 2 (witnessData witness17) scaled17.toList = true := Eq.refl true
private theorem margin17 : marginCheck 10 (adjData adj17) scaled17.toList = true := Eq.refl true
private def vertices17 : Vector code17.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code17.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩]
private def edges17 : List (code17.Vertex × code17.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code17.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code17.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code17.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code17.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inl 2)]
private theorem increasing17 : MostafaCompact.increasing (vertices17.toList.map (vertexKey code17)) = true := Eq.refl true
private theorem verticesChecked17 : (letI := codeOrder code17; vertexVector code17.Vertex) = vertices17 :=
  vertexVector_of_increasing code17 vertices17 increasing17
private theorem edgesChecked17 : ((orderedEdges code17) == edges17) = true := Eq.refl true
private theorem adjRaw17 : ((predecessorsFrom code17 vertices17 edges17).toList == adj17.toList) = true := Eq.refl true
private theorem adjChecked17 : (letI := codeOrder code17; indexedPredecessors code17.graph) = adj17 := by
  rw [← predecessorsFrom_eq, verticesChecked17, beq_iff_eq.mp edgesChecked17]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw17)
private theorem checked17 :
    4 * codeD code17 < (Fintype.card code17.Vertex - 6) * codeC code17 :=
  MostafaFinal.strict_of_compact code17 adj17 witness17 scaled17 2
    adjChecked17.symm bfs17 scores17 margin17

private theorem key17 : MostafaFinal.ScoresOn 3 [[17, 289, 291, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code17 [17, 289, 291, 546] (Eq.refl [17, 289, 291, 546]) (by decide) (by decide +kernel) checked17


private def code18 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 2, 2, 2].get⟩
private def adj18 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [5, 7, 8, 9], [2, 5], [3, 4], [2, 7], [3, 6], [3, 9], [3, 8]]
private def witness18 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled18 : Vector Nat 10 := #v[0, 16, 32, 32, 16, 16, 16, 16, 0, 0]
private theorem bfs18 : bfsCheck 10 (adjData adj18) (witnessData witness18) = true := Eq.refl true
private theorem scores18 : scoresCheck 10 2 (witnessData witness18) scaled18.toList = true := Eq.refl true
private theorem margin18 : marginCheck 10 (adjData adj18) scaled18.toList = true := Eq.refl true
private def vertices18 : Vector code18.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code18.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code18.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code18.extra 3))⟩]
private def edges18 : List (code18.Vertex × code18.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code18.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code18.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code18.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code18.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code18.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code18.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code18.extra 3))⟩, Sum.inl 2)]
private theorem increasing18 : MostafaCompact.increasing (vertices18.toList.map (vertexKey code18)) = true := Eq.refl true
private theorem verticesChecked18 : (letI := codeOrder code18; vertexVector code18.Vertex) = vertices18 :=
  vertexVector_of_increasing code18 vertices18 increasing18
private theorem edgesChecked18 : ((orderedEdges code18) == edges18) = true := Eq.refl true
private theorem adjRaw18 : ((predecessorsFrom code18 vertices18 edges18).toList == adj18.toList) = true := Eq.refl true
private theorem adjChecked18 : (letI := codeOrder code18; indexedPredecessors code18.graph) = adj18 := by
  rw [← predecessorsFrom_eq, verticesChecked18, beq_iff_eq.mp edgesChecked18]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw18)
private theorem checked18 :
    4 * codeD code18 < (Fintype.card code18.Vertex - 6) * codeC code18 :=
  MostafaFinal.strict_of_compact code18 adj18 witness18 scaled18 2
    adjChecked18.symm bfs18 scores18 margin18

private theorem key18 : MostafaFinal.ScoresOn 3 [[17, 290, 290, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code18 [17, 290, 290, 546] (Eq.refl [17, 290, 290, 546]) (by decide) (by decide +kernel) checked18


private def code19 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 1, 4].get⟩
private def adj19 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6, 9], [2, 4], [4, 7], [6, 8], [7, 9], [4, 8]]
private def witness19 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled19 : Vector Nat 10 := #v[0, 8, 18, 14, 21, 0, 6, 1, 1, 6]
private theorem bfs19 : bfsCheck 10 (adjData adj19) (witnessData witness19) = true := Eq.refl true
private theorem scores19 : scoresCheck 10 1 (witnessData witness19) scaled19.toList = true := Eq.refl true
private theorem margin19 : marginCheck 10 (adjData adj19) scaled19.toList = true := Eq.refl true
private def vertices19 : Vector code19.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code19.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code19.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code19.extra 3))⟩]
private def edges19 : List (code19.Vertex × code19.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code19.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code19.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code19.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code19.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code19.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code19.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code19.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inl 2)]
private theorem increasing19 : MostafaCompact.increasing (vertices19.toList.map (vertexKey code19)) = true := Eq.refl true
private theorem verticesChecked19 : (letI := codeOrder code19; vertexVector code19.Vertex) = vertices19 :=
  vertexVector_of_increasing code19 vertices19 increasing19
private theorem edgesChecked19 : ((orderedEdges code19) == edges19) = true := Eq.refl true
private theorem adjRaw19 : ((predecessorsFrom code19 vertices19 edges19).toList == adj19.toList) = true := Eq.refl true
private theorem adjChecked19 : (letI := codeOrder code19; indexedPredecessors code19.graph) = adj19 := by
  rw [← predecessorsFrom_eq, verticesChecked19, beq_iff_eq.mp edgesChecked19]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw19)
private theorem checked19 :
    4 * codeD code19 < (Fintype.card code19.Vertex - 6) * codeC code19 :=
  MostafaFinal.strict_of_compact code19 adj19 witness19 scaled19 1
    adjChecked19.symm bfs19 scores19 margin19

private theorem key19 : MostafaFinal.ScoresOn 3 [[18, 288, 289, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code19 [18, 288, 289, 548] (Eq.refl [18, 288, 289, 548]) (by decide) (by decide +kernel) checked19


private def code20 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 2, 3].get⟩
private def adj20 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7, 9], [2, 6], [4, 5], [4, 8], [7, 9], [4, 8]]
private def witness20 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 4), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled20 : Vector Nat 10 := #v[0, 32, 80, 56, 82, 8, 8, 14, 2, 14]
private theorem bfs20 : bfsCheck 10 (adjData adj20) (witnessData witness20) = true := Eq.refl true
private theorem scores20 : scoresCheck 10 4 (witnessData witness20) scaled20.toList = true := Eq.refl true
private theorem margin20 : marginCheck 10 (adjData adj20) scaled20.toList = true := Eq.refl true
private def vertices20 : Vector code20.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code20.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code20.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code20.extra 3))⟩]
private def edges20 : List (code20.Vertex × code20.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code20.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code20.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code20.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code20.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code20.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inl 2)]
private theorem increasing20 : MostafaCompact.increasing (vertices20.toList.map (vertexKey code20)) = true := Eq.refl true
private theorem verticesChecked20 : (letI := codeOrder code20; vertexVector code20.Vertex) = vertices20 :=
  vertexVector_of_increasing code20 vertices20 increasing20
private theorem edgesChecked20 : ((orderedEdges code20) == edges20) = true := Eq.refl true
private theorem adjRaw20 : ((predecessorsFrom code20 vertices20 edges20).toList == adj20.toList) = true := Eq.refl true
private theorem adjChecked20 : (letI := codeOrder code20; indexedPredecessors code20.graph) = adj20 := by
  rw [← predecessorsFrom_eq, verticesChecked20, beq_iff_eq.mp edgesChecked20]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw20)
private theorem checked20 :
    4 * codeD code20 < (Fintype.card code20.Vertex - 6) * codeC code20 :=
  MostafaFinal.strict_of_compact code20 adj20 witness20 scaled20 4
    adjChecked20.symm bfs20 scores20 margin20

private theorem key20 : MostafaFinal.ScoresOn 3 [[18, 288, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code20 [18, 288, 290, 547] (Eq.refl [18, 288, 290, 547]) (by decide) (by decide +kernel) checked20


private def code21 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 3, 2].get⟩
private def adj21 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 7, 8, 9], [2, 6], [5, 7], [4, 6], [4, 9], [4, 8]]
private def witness21 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled21 : Vector Nat 10 := #v[0, 8, 21, 14, 18, 4, 1, 3, 0, 0]
private theorem bfs21 : bfsCheck 10 (adjData adj21) (witnessData witness21) = true := Eq.refl true
private theorem scores21 : scoresCheck 10 1 (witnessData witness21) scaled21.toList = true := Eq.refl true
private theorem margin21 : marginCheck 10 (adjData adj21) scaled21.toList = true := Eq.refl true
private def vertices21 : Vector code21.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code21.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code21.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code21.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code21.extra 3))⟩]
private def edges21 : List (code21.Vertex × code21.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code21.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code21.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code21.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code21.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code21.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code21.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code21.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code21.extra 3))⟩, Sum.inl 2)]
private theorem increasing21 : MostafaCompact.increasing (vertices21.toList.map (vertexKey code21)) = true := Eq.refl true
private theorem verticesChecked21 : (letI := codeOrder code21; vertexVector code21.Vertex) = vertices21 :=
  vertexVector_of_increasing code21 vertices21 increasing21
private theorem edgesChecked21 : ((orderedEdges code21) == edges21) = true := Eq.refl true
private theorem adjRaw21 : ((predecessorsFrom code21 vertices21 edges21).toList == adj21.toList) = true := Eq.refl true
private theorem adjChecked21 : (letI := codeOrder code21; indexedPredecessors code21.graph) = adj21 := by
  rw [← predecessorsFrom_eq, verticesChecked21, beq_iff_eq.mp edgesChecked21]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw21)
private theorem checked21 :
    4 * codeD code21 < (Fintype.card code21.Vertex - 6) * codeC code21 :=
  MostafaFinal.strict_of_compact code21 adj21 witness21 scaled21 1
    adjChecked21.symm bfs21 scores21 margin21

private theorem key21 : MostafaFinal.ScoresOn 3 [[18, 288, 291, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code21 [18, 288, 291, 546] (Eq.refl [18, 288, 291, 546]) (by decide) (by decide +kernel) checked21


private def code22 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 1, 3].get⟩
private def adj22 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 6, 7, 9], [2, 4], [2, 4], [4, 8], [7, 9], [4, 8]]
private def witness22 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (4, 1), (6, 2), (7, 4), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 4), (6, 4), (4, 4), (5, 4), (2, 2), (3, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled22 : Vector Nat 10 := #v[0, 32, 74, 56, 76, 32, 32, 14, 2, 14]
private theorem bfs22 : bfsCheck 10 (adjData adj22) (witnessData witness22) = true := Eq.refl true
private theorem scores22 : scoresCheck 10 4 (witnessData witness22) scaled22.toList = true := Eq.refl true
private theorem margin22 : marginCheck 10 (adjData adj22) scaled22.toList = true := Eq.refl true
private def vertices22 : Vector code22.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code22.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code22.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code22.extra 3))⟩]
private def edges22 : List (code22.Vertex × code22.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code22.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code22.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code22.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code22.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code22.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code22.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inl 2)]
private theorem increasing22 : MostafaCompact.increasing (vertices22.toList.map (vertexKey code22)) = true := Eq.refl true
private theorem verticesChecked22 : (letI := codeOrder code22; vertexVector code22.Vertex) = vertices22 :=
  vertexVector_of_increasing code22 vertices22 increasing22
private theorem edgesChecked22 : ((orderedEdges code22) == edges22) = true := Eq.refl true
private theorem adjRaw22 : ((predecessorsFrom code22 vertices22 edges22).toList == adj22.toList) = true := Eq.refl true
private theorem adjChecked22 : (letI := codeOrder code22; indexedPredecessors code22.graph) = adj22 := by
  rw [← predecessorsFrom_eq, verticesChecked22, beq_iff_eq.mp edgesChecked22]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw22)
private theorem checked22 :
    4 * codeD code22 < (Fintype.card code22.Vertex - 6) * codeC code22 :=
  MostafaFinal.strict_of_compact code22 adj22 witness22 scaled22 4
    adjChecked22.symm bfs22 scores22 margin22

private theorem key22 : MostafaFinal.ScoresOn 3 [[18, 289, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code22 [18, 289, 289, 547] (Eq.refl [18, 289, 289, 547]) (by decide) (by decide +kernel) checked22


private def code23 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 2, 2].get⟩
private def adj23 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 7, 8, 9], [2, 4], [2, 7], [4, 6], [4, 9], [4, 8]]
private def witness23 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled23 : Vector Nat 10 := #v[0, 8, 19, 14, 15, 12, 4, 3, 0, 0]
private theorem bfs23 : bfsCheck 10 (adjData adj23) (witnessData witness23) = true := Eq.refl true
private theorem scores23 : scoresCheck 10 1 (witnessData witness23) scaled23.toList = true := Eq.refl true
private theorem margin23 : marginCheck 10 (adjData adj23) scaled23.toList = true := Eq.refl true
private def vertices23 : Vector code23.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code23.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code23.extra 3))⟩]
private def edges23 : List (code23.Vertex × code23.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code23.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code23.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code23.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code23.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code23.extra 3))⟩, Sum.inl 2)]
private theorem increasing23 : MostafaCompact.increasing (vertices23.toList.map (vertexKey code23)) = true := Eq.refl true
private theorem verticesChecked23 : (letI := codeOrder code23; vertexVector code23.Vertex) = vertices23 :=
  vertexVector_of_increasing code23 vertices23 increasing23
private theorem edgesChecked23 : ((orderedEdges code23) == edges23) = true := Eq.refl true
private theorem adjRaw23 : ((predecessorsFrom code23 vertices23 edges23).toList == adj23.toList) = true := Eq.refl true
private theorem adjChecked23 : (letI := codeOrder code23; indexedPredecessors code23.graph) = adj23 := by
  rw [← predecessorsFrom_eq, verticesChecked23, beq_iff_eq.mp edgesChecked23]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw23)
private theorem checked23 :
    4 * codeD code23 < (Fintype.card code23.Vertex - 6) * codeC code23 :=
  MostafaFinal.strict_of_compact code23 adj23 witness23 scaled23 1
    adjChecked23.symm bfs23 scores23 margin23

private theorem key23 : MostafaFinal.ScoresOn 3 [[18, 289, 290, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code23 [18, 289, 290, 546] (Eq.refl [18, 289, 290, 546]) (by decide) (by decide +kernel) checked23


private def code24 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 1, 3].get⟩
private def adj24 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 6, 7, 9], [2, 3], [2, 4], [4, 8], [7, 9], [4, 8]]
private def witness24 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled24 : Vector Nat 10 := #v[0, 16, 40, 28, 37, 36, 0, 7, 1, 7]
private theorem bfs24 : bfsCheck 10 (adjData adj24) (witnessData witness24) = true := Eq.refl true
private theorem scores24 : scoresCheck 10 2 (witnessData witness24) scaled24.toList = true := Eq.refl true
private theorem margin24 : marginCheck 10 (adjData adj24) scaled24.toList = true := Eq.refl true
private def vertices24 : Vector code24.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code24.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code24.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code24.extra 3))⟩]
private def edges24 : List (code24.Vertex × code24.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code24.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code24.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code24.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code24.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code24.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code24.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code24.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code24.extra 3))⟩, Sum.inl 2)]
private theorem increasing24 : MostafaCompact.increasing (vertices24.toList.map (vertexKey code24)) = true := Eq.refl true
private theorem verticesChecked24 : (letI := codeOrder code24; vertexVector code24.Vertex) = vertices24 :=
  vertexVector_of_increasing code24 vertices24 increasing24
private theorem edgesChecked24 : ((orderedEdges code24) == edges24) = true := Eq.refl true
private theorem adjRaw24 : ((predecessorsFrom code24 vertices24 edges24).toList == adj24.toList) = true := Eq.refl true
private theorem adjChecked24 : (letI := codeOrder code24; indexedPredecessors code24.graph) = adj24 := by
  rw [← predecessorsFrom_eq, verticesChecked24, beq_iff_eq.mp edgesChecked24]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw24)
private theorem checked24 :
    4 * codeD code24 < (Fintype.card code24.Vertex - 6) * codeC code24 :=
  MostafaFinal.strict_of_compact code24 adj24 witness24 scaled24 2
    adjChecked24.symm bfs24 scores24 margin24

private theorem key24 : MostafaFinal.ScoresOn 3 [[19, 288, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code24 [19, 288, 289, 547] (Eq.refl [19, 288, 289, 547]) (by decide) (by decide +kernel) checked24


private def code25 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 2, 2].get⟩
private def adj25 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 7, 8, 9], [2, 3], [2, 7], [4, 6], [4, 9], [4, 8]]
private def witness25 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 2), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 2), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled25 : Vector Nat 10 := #v[0, 16, 43, 28, 33, 36, 5, 3, 0, 0]
private theorem bfs25 : bfsCheck 10 (adjData adj25) (witnessData witness25) = true := Eq.refl true
private theorem scores25 : scoresCheck 10 2 (witnessData witness25) scaled25.toList = true := Eq.refl true
private theorem margin25 : marginCheck 10 (adjData adj25) scaled25.toList = true := Eq.refl true
private def vertices25 : Vector code25.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code25.extra 3))⟩]
private def edges25 : List (code25.Vertex × code25.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code25.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code25.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code25.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code25.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code25.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inl 2)]
private theorem increasing25 : MostafaCompact.increasing (vertices25.toList.map (vertexKey code25)) = true := Eq.refl true
private theorem verticesChecked25 : (letI := codeOrder code25; vertexVector code25.Vertex) = vertices25 :=
  vertexVector_of_increasing code25 vertices25 increasing25
private theorem edgesChecked25 : ((orderedEdges code25) == edges25) = true := Eq.refl true
private theorem adjRaw25 : ((predecessorsFrom code25 vertices25 edges25).toList == adj25.toList) = true := Eq.refl true
private theorem adjChecked25 : (letI := codeOrder code25; indexedPredecessors code25.graph) = adj25 := by
  rw [← predecessorsFrom_eq, verticesChecked25, beq_iff_eq.mp edgesChecked25]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw25)
private theorem checked25 :
    4 * codeD code25 < (Fintype.card code25.Vertex - 6) * codeC code25 :=
  MostafaFinal.strict_of_compact code25 adj25 witness25 scaled25 2
    adjChecked25.symm bfs25 scores25 margin25

private theorem key25 : MostafaFinal.ScoresOn 3 [[19, 288, 290, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code25 [19, 288, 290, 546] (Eq.refl [19, 288, 290, 546]) (by decide) (by decide +kernel) checked25

def keys : List (List ℕ) := [[16, 290, 291, 546],
  [17, 288, 289, 549],
  [17, 288, 290, 548],
  [17, 288, 291, 547],
  [17, 288, 292, 546],
  [17, 289, 289, 548],
  [17, 289, 290, 547],
  [17, 289, 291, 546],
  [17, 290, 290, 546],
  [18, 288, 289, 548],
  [18, 288, 290, 547],
  [18, 288, 291, 546],
  [18, 289, 289, 547],
  [18, 289, 290, 546],
  [19, 288, 289, 547],
  [19, 288, 290, 546]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key10, MostafaFinal.scoresOn_append.mpr
        ⟨key11, MostafaFinal.scoresOn_append.mpr
          ⟨key12, MostafaFinal.scoresOn_append.mpr
            ⟨key13, MostafaFinal.scoresOn_append.mpr
              ⟨key14, MostafaFinal.scoresOn_append.mpr
                ⟨key15, MostafaFinal.scoresOn_append.mpr
                  ⟨key16, MostafaFinal.scoresOn_append.mpr
                    ⟨key17, MostafaFinal.scoresOn_append.mpr
                      ⟨key18, MostafaFinal.scoresOn_append.mpr
                        ⟨key19, MostafaFinal.scoresOn_append.mpr
                          ⟨key20, MostafaFinal.scoresOn_append.mpr
                            ⟨key21, MostafaFinal.scoresOn_append.mpr
                              ⟨key22, MostafaFinal.scoresOn_append.mpr
                                ⟨key23, MostafaFinal.scoresOn_append.mpr
                                  ⟨key24, key25⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At10N16
