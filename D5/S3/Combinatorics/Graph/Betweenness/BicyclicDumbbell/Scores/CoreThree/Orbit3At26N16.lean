/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At26N16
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
namespace Orbit3At26N16

private def code26 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 1, 1, 2].get⟩
private def adj26 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 6, 7], [1, 6], [5, 7, 8, 9], [2, 4], [2, 3], [2, 4], [4, 9], [4, 8]]
private def witness26 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (5, 1), (7, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (4, 1), (6, 2), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (3, 1), (5, 2), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled26 : Vector Nat 10 := #v[0, 16, 41, 28, 29, 15, 36, 15, 0, 0]
private theorem bfs26 : bfsCheck 10 (adjData adj26) (witnessData witness26) = true := Eq.refl true
private theorem scores26 : scoresCheck 10 2 (witnessData witness26) scaled26.toList = true := Eq.refl true
private theorem margin26 : marginCheck 10 (adjData adj26) scaled26.toList = true := Eq.refl true
private def vertices26 : Vector code26.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩]
private def edges26 : List (code26.Vertex × code26.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code26.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code26.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code26.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inl 2)]
private theorem increasing26 : MostafaCompact.increasing (vertices26.toList.map (vertexKey code26)) = true := Eq.refl true
private theorem verticesChecked26 : (letI := codeOrder code26; vertexVector code26.Vertex) = vertices26 :=
  vertexVector_of_increasing code26 vertices26 increasing26
private theorem edgesChecked26 : ((orderedEdges code26) == edges26) = true := Eq.refl true
private theorem adjRaw26 : ((predecessorsFrom code26 vertices26 edges26).toList == adj26.toList) = true := Eq.refl true
private theorem adjChecked26 : (letI := codeOrder code26; indexedPredecessors code26.graph) = adj26 := by
  rw [← predecessorsFrom_eq, verticesChecked26, beq_iff_eq.mp edgesChecked26]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw26)
private theorem checked26 :
    4 * codeD code26 < (Fintype.card code26.Vertex - 6) * codeC code26 :=
  MostafaFinal.strict_of_compact code26 adj26 witness26 scaled26 2
    adjChecked26.symm bfs26 scores26 margin26

private theorem key26 : MostafaFinal.ScoresOn 3 [[19, 289, 289, 546]] :=
  MostafaFinal.scoresOn_singleton_of_serial code26 [19, 289, 289, 546] (Eq.refl [19, 289, 289, 546]) (by decide) (by decide +kernel) checked26


private def code27 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 1, 7].get⟩
private def adj27 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 3, 4, 10], [1, 2], [2, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]
private def witness27 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled27 : Vector Nat 11 := #v[0, 18, 51, 0, 24, 18, 12, 9, 12, 18, 24]
private theorem bfs27 : bfsCheck 11 (adjData adj27) (witnessData witness27) = true := Eq.refl true
private theorem scores27 : scoresCheck 11 2 (witnessData witness27) scaled27.toList = true := Eq.refl true
private theorem margin27 : marginCheck 11 (adjData adj27) scaled27.toList = true := Eq.refl true
private def vertices27 : Vector code27.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code27.extra 3))⟩]
private def edges27 : List (code27.Vertex × code27.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inl 2)]
private theorem increasing27 : MostafaCompact.increasing (vertices27.toList.map (vertexKey code27)) = true := Eq.refl true
private theorem verticesChecked27 : (letI := codeOrder code27; vertexVector code27.Vertex) = vertices27 :=
  vertexVector_of_increasing code27 vertices27 increasing27
private theorem edgesChecked27 : ((orderedEdges code27) == edges27) = true := Eq.refl true
private theorem adjRaw27 : ((predecessorsFrom code27 vertices27 edges27).toList == adj27.toList) = true := Eq.refl true
private theorem adjChecked27 : (letI := codeOrder code27; indexedPredecessors code27.graph) = adj27 := by
  rw [← predecessorsFrom_eq, verticesChecked27, beq_iff_eq.mp edgesChecked27]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw27)
private theorem checked27 :
    4 * codeD code27 < (Fintype.card code27.Vertex - 6) * codeC code27 :=
  MostafaFinal.strict_of_compact code27 adj27 witness27 scaled27 2
    adjChecked27.symm bfs27 scores27 margin27

private theorem key27 : MostafaFinal.ScoresOn 3 [[16, 288, 289, 551]] :=
  MostafaFinal.scoresOn_singleton_of_serial code27 [16, 288, 289, 551] (Eq.refl [16, 288, 289, 551]) (by decide) (by decide +kernel) checked27


private def code28 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 2, 6].get⟩
private def adj28 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 4, 5, 10], [1, 4], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]
private def witness28 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 2), (4, 2), (3, 2)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled28 : Vector Nat 11 := #v[0, 25, 56, 2, 7, 22, 14, 6, 6, 14, 22]
private theorem bfs28 : bfsCheck 11 (adjData adj28) (witnessData witness28) = true := Eq.refl true
private theorem scores28 : scoresCheck 11 2 (witnessData witness28) scaled28.toList = true := Eq.refl true
private theorem margin28 : marginCheck 11 (adjData adj28) scaled28.toList = true := Eq.refl true
private def vertices28 : Vector code28.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code28.extra 3))⟩]
private def edges28 : List (code28.Vertex × code28.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inl 2)]
private theorem increasing28 : MostafaCompact.increasing (vertices28.toList.map (vertexKey code28)) = true := Eq.refl true
private theorem verticesChecked28 : (letI := codeOrder code28; vertexVector code28.Vertex) = vertices28 :=
  vertexVector_of_increasing code28 vertices28 increasing28
private theorem edgesChecked28 : ((orderedEdges code28) == edges28) = true := Eq.refl true
private theorem adjRaw28 : ((predecessorsFrom code28 vertices28 edges28).toList == adj28.toList) = true := Eq.refl true
private theorem adjChecked28 : (letI := codeOrder code28; indexedPredecessors code28.graph) = adj28 := by
  rw [← predecessorsFrom_eq, verticesChecked28, beq_iff_eq.mp edgesChecked28]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw28)
private theorem checked28 :
    4 * codeD code28 < (Fintype.card code28.Vertex - 6) * codeC code28 :=
  MostafaFinal.strict_of_compact code28 adj28 witness28 scaled28 2
    adjChecked28.symm bfs28 scores28 margin28

private theorem key28 : MostafaFinal.ScoresOn 3 [[16, 288, 290, 550]] :=
  MostafaFinal.scoresOn_singleton_of_serial code28 [16, 288, 290, 550] (Eq.refl [16, 288, 290, 550]) (by decide) (by decide +kernel) checked28


private def code29 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 3, 5].get⟩
private def adj29 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 5, 6, 10], [1, 4], [3, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [2, 9]]
private def witness29 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (5, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled29 : Vector Nat 11 := #v[0, 30, 58, 4, 2, 12, 19, 9, 4, 9, 19]
private theorem bfs29 : bfsCheck 11 (adjData adj29) (witnessData witness29) = true := Eq.refl true
private theorem scores29 : scoresCheck 11 2 (witnessData witness29) scaled29.toList = true := Eq.refl true
private theorem margin29 : marginCheck 11 (adjData adj29) scaled29.toList = true := Eq.refl true
private def vertices29 : Vector code29.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code29.extra 3))⟩]
private def edges29 : List (code29.Vertex × code29.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code29.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code29.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code29.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code29.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code29.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inl 2)]
private theorem increasing29 : MostafaCompact.increasing (vertices29.toList.map (vertexKey code29)) = true := Eq.refl true
private theorem verticesChecked29 : (letI := codeOrder code29; vertexVector code29.Vertex) = vertices29 :=
  vertexVector_of_increasing code29 vertices29 increasing29
private theorem edgesChecked29 : ((orderedEdges code29) == edges29) = true := Eq.refl true
private theorem adjRaw29 : ((predecessorsFrom code29 vertices29 edges29).toList == adj29.toList) = true := Eq.refl true
private theorem adjChecked29 : (letI := codeOrder code29; indexedPredecessors code29.graph) = adj29 := by
  rw [← predecessorsFrom_eq, verticesChecked29, beq_iff_eq.mp edgesChecked29]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw29)
private theorem checked29 :
    4 * codeD code29 < (Fintype.card code29.Vertex - 6) * codeC code29 :=
  MostafaFinal.strict_of_compact code29 adj29 witness29 scaled29 2
    adjChecked29.symm bfs29 scores29 margin29

private theorem key29 : MostafaFinal.ScoresOn 3 [[16, 288, 291, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code29 [16, 288, 291, 549] (Eq.refl [16, 288, 291, 549]) (by decide) (by decide +kernel) checked29


private def code30 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 4, 4].get⟩
private def adj30 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 6, 7, 10], [1, 4], [3, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [2, 9]]
private def witness30 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled30 : Vector Nat 11 := #v[0, 34, 57, 11, 5, 8, 17, 14, 2, 2, 14]
private theorem bfs30 : bfsCheck 11 (adjData adj30) (witnessData witness30) = true := Eq.refl true
private theorem scores30 : scoresCheck 11 2 (witnessData witness30) scaled30.toList = true := Eq.refl true
private theorem margin30 : marginCheck 11 (adjData adj30) scaled30.toList = true := Eq.refl true
private def vertices30 : Vector code30.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code30.extra 3))⟩]
private def edges30 : List (code30.Vertex × code30.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code30.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code30.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code30.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code30.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inl 2)]
private theorem increasing30 : MostafaCompact.increasing (vertices30.toList.map (vertexKey code30)) = true := Eq.refl true
private theorem verticesChecked30 : (letI := codeOrder code30; vertexVector code30.Vertex) = vertices30 :=
  vertexVector_of_increasing code30 vertices30 increasing30
private theorem edgesChecked30 : ((orderedEdges code30) == edges30) = true := Eq.refl true
private theorem adjRaw30 : ((predecessorsFrom code30 vertices30 edges30).toList == adj30.toList) = true := Eq.refl true
private theorem adjChecked30 : (letI := codeOrder code30; indexedPredecessors code30.graph) = adj30 := by
  rw [← predecessorsFrom_eq, verticesChecked30, beq_iff_eq.mp edgesChecked30]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw30)
private theorem checked30 :
    4 * codeD code30 < (Fintype.card code30.Vertex - 6) * codeC code30 :=
  MostafaFinal.strict_of_compact code30 adj30 witness30 scaled30 2
    adjChecked30.symm bfs30 scores30 margin30

private theorem key30 : MostafaFinal.ScoresOn 3 [[16, 288, 292, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code30 [16, 288, 292, 548] (Eq.refl [16, 288, 292, 548]) (by decide) (by decide +kernel) checked30


private def code31 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 5, 3].get⟩
private def adj31 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 7, 9, 10], [1, 4], [3, 5], [4, 6], [5, 10], [2, 8], [7, 9], [2, 8], [2, 6]]
private def witness31 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled31 : Vector Nat 11 := #v[0, 36, 53, 16, 8, 6, 12, 8, 1, 8, 20]
private theorem bfs31 : bfsCheck 11 (adjData adj31) (witnessData witness31) = true := Eq.refl true
private theorem scores31 : scoresCheck 11 2 (witnessData witness31) scaled31.toList = true := Eq.refl true
private theorem margin31 : marginCheck 11 (adjData adj31) scaled31.toList = true := Eq.refl true
private def vertices31 : Vector code31.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code31.extra 2))⟩]
private def edges31 : List (code31.Vertex × code31.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code31.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code31.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code31.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inl 2)]
private theorem increasing31 : MostafaCompact.increasing (vertices31.toList.map (vertexKey code31)) = true := Eq.refl true
private theorem verticesChecked31 : (letI := codeOrder code31; vertexVector code31.Vertex) = vertices31 :=
  vertexVector_of_increasing code31 vertices31 increasing31
private theorem edgesChecked31 : ((orderedEdges code31) == edges31) = true := Eq.refl true
private theorem adjRaw31 : ((predecessorsFrom code31 vertices31 edges31).toList == adj31.toList) = true := Eq.refl true
private theorem adjChecked31 : (letI := codeOrder code31; indexedPredecessors code31.graph) = adj31 := by
  rw [← predecessorsFrom_eq, verticesChecked31, beq_iff_eq.mp edgesChecked31]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw31)
private theorem checked31 :
    4 * codeD code31 < (Fintype.card code31.Vertex - 6) * codeC code31 :=
  MostafaFinal.strict_of_compact code31 adj31 witness31 scaled31 2
    adjChecked31.symm bfs31 scores31 margin31

private theorem key31 : MostafaFinal.ScoresOn 3 [[16, 288, 293, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code31 [16, 288, 293, 547] (Eq.refl [16, 288, 293, 547]) (by decide) (by decide +kernel) checked31


private def code32 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 1, 6].get⟩
private def adj32 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 4], [3, 4, 5, 10], [1, 2], [1, 2], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]
private def witness32 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 2), (4, 2), (3, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled32 : Vector Nat 11 := #v[0, 19, 55, 14, 14, 22, 14, 6, 6, 14, 22]
private theorem bfs32 : bfsCheck 11 (adjData adj32) (witnessData witness32) = true := Eq.refl true
private theorem scores32 : scoresCheck 11 2 (witnessData witness32) scaled32.toList = true := Eq.refl true
private theorem margin32 : marginCheck 11 (adjData adj32) scaled32.toList = true := Eq.refl true
private def vertices32 : Vector code32.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code32.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code32.extra 3))⟩]
private def edges32 : List (code32.Vertex × code32.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code32.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code32.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inl 2)]
private theorem increasing32 : MostafaCompact.increasing (vertices32.toList.map (vertexKey code32)) = true := Eq.refl true
private theorem verticesChecked32 : (letI := codeOrder code32; vertexVector code32.Vertex) = vertices32 :=
  vertexVector_of_increasing code32 vertices32 increasing32
private theorem edgesChecked32 : ((orderedEdges code32) == edges32) = true := Eq.refl true
private theorem adjRaw32 : ((predecessorsFrom code32 vertices32 edges32).toList == adj32.toList) = true := Eq.refl true
private theorem adjChecked32 : (letI := codeOrder code32; indexedPredecessors code32.graph) = adj32 := by
  rw [← predecessorsFrom_eq, verticesChecked32, beq_iff_eq.mp edgesChecked32]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw32)
private theorem checked32 :
    4 * codeD code32 < (Fintype.card code32.Vertex - 6) * codeC code32 :=
  MostafaFinal.strict_of_compact code32 adj32 witness32 scaled32 2
    adjChecked32.symm bfs32 scores32 margin32

private theorem key32 : MostafaFinal.ScoresOn 3 [[16, 289, 289, 550]] :=
  MostafaFinal.scoresOn_singleton_of_serial code32 [16, 289, 289, 550] (Eq.refl [16, 289, 289, 550]) (by decide) (by decide +kernel) checked32


private def code33 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 2, 5].get⟩
private def adj33 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 4], [3, 5, 6, 10], [1, 2], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [2, 9]]
private def witness33 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled33 : Vector Nat 11 := #v[0, 20, 56, 24, 4, 12, 19, 9, 4, 9, 19]
private theorem bfs33 : bfsCheck 11 (adjData adj33) (witnessData witness33) = true := Eq.refl true
private theorem scores33 : scoresCheck 11 2 (witnessData witness33) scaled33.toList = true := Eq.refl true
private theorem margin33 : marginCheck 11 (adjData adj33) scaled33.toList = true := Eq.refl true
private def vertices33 : Vector code33.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code33.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code33.extra 3))⟩]
private def edges33 : List (code33.Vertex × code33.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code33.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code33.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code33.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inl 2)]
private theorem increasing33 : MostafaCompact.increasing (vertices33.toList.map (vertexKey code33)) = true := Eq.refl true
private theorem verticesChecked33 : (letI := codeOrder code33; vertexVector code33.Vertex) = vertices33 :=
  vertexVector_of_increasing code33 vertices33 increasing33
private theorem edgesChecked33 : ((orderedEdges code33) == edges33) = true := Eq.refl true
private theorem adjRaw33 : ((predecessorsFrom code33 vertices33 edges33).toList == adj33.toList) = true := Eq.refl true
private theorem adjChecked33 : (letI := codeOrder code33; indexedPredecessors code33.graph) = adj33 := by
  rw [← predecessorsFrom_eq, verticesChecked33, beq_iff_eq.mp edgesChecked33]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw33)
private theorem checked33 :
    4 * codeD code33 < (Fintype.card code33.Vertex - 6) * codeC code33 :=
  MostafaFinal.strict_of_compact code33 adj33 witness33 scaled33 2
    adjChecked33.symm bfs33 scores33 margin33

private theorem key33 : MostafaFinal.ScoresOn 3 [[16, 289, 290, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code33 [16, 289, 290, 549] (Eq.refl [16, 289, 290, 549]) (by decide) (by decide +kernel) checked33


private def code34 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 3, 4].get⟩
private def adj34 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 4], [3, 6, 7, 10], [1, 2], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [2, 9]]
private def witness34 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled34 : Vector Nat 11 := #v[0, 26, 55, 27, 7, 9, 16, 14, 2, 2, 14]
private theorem bfs34 : bfsCheck 11 (adjData adj34) (witnessData witness34) = true := Eq.refl true
private theorem scores34 : scoresCheck 11 2 (witnessData witness34) scaled34.toList = true := Eq.refl true
private theorem margin34 : marginCheck 11 (adjData adj34) scaled34.toList = true := Eq.refl true
private def vertices34 : Vector code34.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code34.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code34.extra 3))⟩]
private def edges34 : List (code34.Vertex × code34.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code34.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code34.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code34.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code34.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code34.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code34.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inl 2)]
private theorem increasing34 : MostafaCompact.increasing (vertices34.toList.map (vertexKey code34)) = true := Eq.refl true
private theorem verticesChecked34 : (letI := codeOrder code34; vertexVector code34.Vertex) = vertices34 :=
  vertexVector_of_increasing code34 vertices34 increasing34
private theorem edgesChecked34 : ((orderedEdges code34) == edges34) = true := Eq.refl true
private theorem adjRaw34 : ((predecessorsFrom code34 vertices34 edges34).toList == adj34.toList) = true := Eq.refl true
private theorem adjChecked34 : (letI := codeOrder code34; indexedPredecessors code34.graph) = adj34 := by
  rw [← predecessorsFrom_eq, verticesChecked34, beq_iff_eq.mp edgesChecked34]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw34)
private theorem checked34 :
    4 * codeD code34 < (Fintype.card code34.Vertex - 6) * codeC code34 :=
  MostafaFinal.strict_of_compact code34 adj34 witness34 scaled34 2
    adjChecked34.symm bfs34 scores34 margin34

private theorem key34 : MostafaFinal.ScoresOn 3 [[16, 289, 291, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code34 [16, 289, 291, 548] (Eq.refl [16, 289, 291, 548]) (by decide) (by decide +kernel) checked34


private def code35 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 4, 3].get⟩
private def adj35 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 4], [3, 7, 8, 10], [1, 2], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [8, 10], [2, 9]]
private def witness35 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled35 : Vector Nat 11 := #v[0, 30, 51, 28, 10, 8, 12, 18, 8, 1, 8]
private theorem bfs35 : bfsCheck 11 (adjData adj35) (witnessData witness35) = true := Eq.refl true
private theorem scores35 : scoresCheck 11 2 (witnessData witness35) scaled35.toList = true := Eq.refl true
private theorem margin35 : marginCheck 11 (adjData adj35) scaled35.toList = true := Eq.refl true
private def vertices35 : Vector code35.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code35.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code35.extra 3))⟩]
private def edges35 : List (code35.Vertex × code35.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code35.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code35.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code35.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code35.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code35.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code35.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code35.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inl 2)]
private theorem increasing35 : MostafaCompact.increasing (vertices35.toList.map (vertexKey code35)) = true := Eq.refl true
private theorem verticesChecked35 : (letI := codeOrder code35; vertexVector code35.Vertex) = vertices35 :=
  vertexVector_of_increasing code35 vertices35 increasing35
private theorem edgesChecked35 : ((orderedEdges code35) == edges35) = true := Eq.refl true
private theorem adjRaw35 : ((predecessorsFrom code35 vertices35 edges35).toList == adj35.toList) = true := Eq.refl true
private theorem adjChecked35 : (letI := codeOrder code35; indexedPredecessors code35.graph) = adj35 := by
  rw [← predecessorsFrom_eq, verticesChecked35, beq_iff_eq.mp edgesChecked35]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw35)
private theorem checked35 :
    4 * codeD code35 < (Fintype.card code35.Vertex - 6) * codeC code35 :=
  MostafaFinal.strict_of_compact code35 adj35 witness35 scaled35 2
    adjChecked35.symm bfs35 scores35 margin35

private theorem key35 : MostafaFinal.ScoresOn 3 [[16, 289, 292, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code35 [16, 289, 292, 547] (Eq.refl [16, 289, 292, 547]) (by decide) (by decide +kernel) checked35


private def code36 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 2, 4].get⟩
private def adj36 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [4, 6, 7, 10], [1, 4], [2, 3], [1, 6], [2, 5], [2, 8], [7, 9], [8, 10], [2, 9]]
private def witness36 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled36 : Vector Nat 11 := #v[0, 22, 54, 15, 21, 15, 21, 14, 2, 2, 14]
private theorem bfs36 : bfsCheck 11 (adjData adj36) (witnessData witness36) = true := Eq.refl true
private theorem scores36 : scoresCheck 11 2 (witnessData witness36) scaled36.toList = true := Eq.refl true
private theorem margin36 : marginCheck 11 (adjData adj36) scaled36.toList = true := Eq.refl true
private def vertices36 : Vector code36.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code36.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code36.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code36.extra 3))⟩]
private def edges36 : List (code36.Vertex × code36.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code36.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code36.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code36.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code36.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code36.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code36.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code36.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code36.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code36.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code36.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inl 2)]
private theorem increasing36 : MostafaCompact.increasing (vertices36.toList.map (vertexKey code36)) = true := Eq.refl true
private theorem verticesChecked36 : (letI := codeOrder code36; vertexVector code36.Vertex) = vertices36 :=
  vertexVector_of_increasing code36 vertices36 increasing36
private theorem edgesChecked36 : ((orderedEdges code36) == edges36) = true := Eq.refl true
private theorem adjRaw36 : ((predecessorsFrom code36 vertices36 edges36).toList == adj36.toList) = true := Eq.refl true
private theorem adjChecked36 : (letI := codeOrder code36; indexedPredecessors code36.graph) = adj36 := by
  rw [← predecessorsFrom_eq, verticesChecked36, beq_iff_eq.mp edgesChecked36]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw36)
private theorem checked36 :
    4 * codeD code36 < (Fintype.card code36.Vertex - 6) * codeC code36 :=
  MostafaFinal.strict_of_compact code36 adj36 witness36 scaled36 2
    adjChecked36.symm bfs36 scores36 margin36

private theorem key36 : MostafaFinal.ScoresOn 3 [[16, 290, 290, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code36 [16, 290, 290, 548] (Eq.refl [16, 290, 290, 548]) (by decide) (by decide +kernel) checked36


private def code37 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 3, 3].get⟩
private def adj37 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [4, 7, 8, 10], [1, 4], [2, 3], [1, 6], [5, 7], [2, 6], [2, 9], [8, 10], [2, 9]]
private def witness37 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled37 : Vector Nat 11 := #v[0, 24, 49, 22, 26, 10, 14, 18, 8, 1, 8]
private theorem bfs37 : bfsCheck 11 (adjData adj37) (witnessData witness37) = true := Eq.refl true
private theorem scores37 : scoresCheck 11 2 (witnessData witness37) scaled37.toList = true := Eq.refl true
private theorem margin37 : marginCheck 11 (adjData adj37) scaled37.toList = true := Eq.refl true
private def vertices37 : Vector code37.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code37.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code37.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code37.extra 3))⟩]
private def edges37 : List (code37.Vertex × code37.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code37.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code37.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code37.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code37.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code37.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code37.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code37.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code37.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code37.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inl 2)]
private theorem increasing37 : MostafaCompact.increasing (vertices37.toList.map (vertexKey code37)) = true := Eq.refl true
private theorem verticesChecked37 : (letI := codeOrder code37; vertexVector code37.Vertex) = vertices37 :=
  vertexVector_of_increasing code37 vertices37 increasing37
private theorem edgesChecked37 : ((orderedEdges code37) == edges37) = true := Eq.refl true
private theorem adjRaw37 : ((predecessorsFrom code37 vertices37 edges37).toList == adj37.toList) = true := Eq.refl true
private theorem adjChecked37 : (letI := codeOrder code37; indexedPredecessors code37.graph) = adj37 := by
  rw [← predecessorsFrom_eq, verticesChecked37, beq_iff_eq.mp edgesChecked37]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw37)
private theorem checked37 :
    4 * codeD code37 < (Fintype.card code37.Vertex - 6) * codeC code37 :=
  MostafaFinal.strict_of_compact code37 adj37 witness37 scaled37 2
    adjChecked37.symm bfs37 scores37 margin37

private theorem key37 : MostafaFinal.ScoresOn 3 [[16, 290, 291, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code37 [16, 290, 291, 547] (Eq.refl [16, 290, 291, 547]) (by decide) (by decide +kernel) checked37


private def code38 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 1, 6].get⟩
private def adj38 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5, 10], [2, 3], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [3, 9]]
private def witness38 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled38 : Vector Nat 11 := #v[0, 9, 16, 27, 0, 11, 7, 3, 3, 7, 11]
private theorem bfs38 : bfsCheck 11 (adjData adj38) (witnessData witness38) = true := Eq.refl true
private theorem scores38 : scoresCheck 11 1 (witnessData witness38) scaled38.toList = true := Eq.refl true
private theorem margin38 : marginCheck 11 (adjData adj38) scaled38.toList = true := Eq.refl true
private def vertices38 : Vector code38.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code38.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code38.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code38.extra 3))⟩]
private def edges38 : List (code38.Vertex × code38.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code38.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code38.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code38.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code38.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inl 2)]
private theorem increasing38 : MostafaCompact.increasing (vertices38.toList.map (vertexKey code38)) = true := Eq.refl true
private theorem verticesChecked38 : (letI := codeOrder code38; vertexVector code38.Vertex) = vertices38 :=
  vertexVector_of_increasing code38 vertices38 increasing38
private theorem edgesChecked38 : ((orderedEdges code38) == edges38) = true := Eq.refl true
private theorem adjRaw38 : ((predecessorsFrom code38 vertices38 edges38).toList == adj38.toList) = true := Eq.refl true
private theorem adjChecked38 : (letI := codeOrder code38; indexedPredecessors code38.graph) = adj38 := by
  rw [← predecessorsFrom_eq, verticesChecked38, beq_iff_eq.mp edgesChecked38]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw38)
private theorem checked38 :
    4 * codeD code38 < (Fintype.card code38.Vertex - 6) * codeC code38 :=
  MostafaFinal.strict_of_compact code38 adj38 witness38 scaled38 1
    adjChecked38.symm bfs38 scores38 margin38

private theorem key38 : MostafaFinal.ScoresOn 3 [[17, 288, 289, 550]] :=
  MostafaFinal.scoresOn_singleton_of_serial code38 [17, 288, 289, 550] (Eq.refl [17, 288, 289, 550]) (by decide) (by decide +kernel) checked38


private def code39 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 2, 5].get⟩
private def adj39 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6, 10], [2, 5], [3, 4], [3, 7], [6, 8], [7, 9], [8, 10], [3, 9]]
private def witness39 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 4), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (5, 4), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled39 : Vector Nat 11 := #v[0, 36, 76, 114, 6, 12, 38, 18, 8, 18, 38]
private theorem bfs39 : bfsCheck 11 (adjData adj39) (witnessData witness39) = true := Eq.refl true
private theorem scores39 : scoresCheck 11 4 (witnessData witness39) scaled39.toList = true := Eq.refl true
private theorem margin39 : marginCheck 11 (adjData adj39) scaled39.toList = true := Eq.refl true
private def vertices39 : Vector code39.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code39.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code39.extra 3))⟩]
private def edges39 : List (code39.Vertex × code39.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code39.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code39.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code39.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code39.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code39.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code39.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code39.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code39.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inl 2)]
private theorem increasing39 : MostafaCompact.increasing (vertices39.toList.map (vertexKey code39)) = true := Eq.refl true
private theorem verticesChecked39 : (letI := codeOrder code39; vertexVector code39.Vertex) = vertices39 :=
  vertexVector_of_increasing code39 vertices39 increasing39
private theorem edgesChecked39 : ((orderedEdges code39) == edges39) = true := Eq.refl true
private theorem adjRaw39 : ((predecessorsFrom code39 vertices39 edges39).toList == adj39.toList) = true := Eq.refl true
private theorem adjChecked39 : (letI := codeOrder code39; indexedPredecessors code39.graph) = adj39 := by
  rw [← predecessorsFrom_eq, verticesChecked39, beq_iff_eq.mp edgesChecked39]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw39)
private theorem checked39 :
    4 * codeD code39 < (Fintype.card code39.Vertex - 6) * codeC code39 :=
  MostafaFinal.strict_of_compact code39 adj39 witness39 scaled39 4
    adjChecked39.symm bfs39 scores39 margin39

private theorem key39 : MostafaFinal.ScoresOn 3 [[17, 288, 290, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code39 [17, 288, 290, 549] (Eq.refl [17, 288, 290, 549]) (by decide) (by decide +kernel) checked39


private def code40 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 3, 4].get⟩
private def adj40 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 6, 7, 10], [2, 5], [4, 6], [3, 5], [3, 8], [7, 9], [8, 10], [3, 9]]
private def witness40 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled40 : Vector Nat 11 := #v[0, 9, 21, 28, 3, 1, 5, 7, 1, 1, 7]
private theorem bfs40 : bfsCheck 11 (adjData adj40) (witnessData witness40) = true := Eq.refl true
private theorem scores40 : scoresCheck 11 1 (witnessData witness40) scaled40.toList = true := Eq.refl true
private theorem margin40 : marginCheck 11 (adjData adj40) scaled40.toList = true := Eq.refl true
private def vertices40 : Vector code40.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code40.extra 3))⟩]
private def edges40 : List (code40.Vertex × code40.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code40.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code40.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code40.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code40.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code40.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code40.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inl 2)]
private theorem increasing40 : MostafaCompact.increasing (vertices40.toList.map (vertexKey code40)) = true := Eq.refl true
private theorem verticesChecked40 : (letI := codeOrder code40; vertexVector code40.Vertex) = vertices40 :=
  vertexVector_of_increasing code40 vertices40 increasing40
private theorem edgesChecked40 : ((orderedEdges code40) == edges40) = true := Eq.refl true
private theorem adjRaw40 : ((predecessorsFrom code40 vertices40 edges40).toList == adj40.toList) = true := Eq.refl true
private theorem adjChecked40 : (letI := codeOrder code40; indexedPredecessors code40.graph) = adj40 := by
  rw [← predecessorsFrom_eq, verticesChecked40, beq_iff_eq.mp edgesChecked40]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw40)
private theorem checked40 :
    4 * codeD code40 < (Fintype.card code40.Vertex - 6) * codeC code40 :=
  MostafaFinal.strict_of_compact code40 adj40 witness40 scaled40 1
    adjChecked40.symm bfs40 scores40 margin40

private theorem key40 : MostafaFinal.ScoresOn 3 [[17, 288, 291, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code40 [17, 288, 291, 548] (Eq.refl [17, 288, 291, 548]) (by decide) (by decide +kernel) checked40


private def code41 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 4, 3].get⟩
private def adj41 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 7, 8, 10], [2, 5], [4, 6], [5, 7], [3, 6], [3, 9], [8, 10], [3, 9]]
private def witness41 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (5, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled41 : Vector Nat 11 := #v[0, 36, 90, 106, 26, 12, 14, 30, 16, 2, 16]
private theorem bfs41 : bfsCheck 11 (adjData adj41) (witnessData witness41) = true := Eq.refl true
private theorem scores41 : scoresCheck 11 4 (witnessData witness41) scaled41.toList = true := Eq.refl true
private theorem margin41 : marginCheck 11 (adjData adj41) scaled41.toList = true := Eq.refl true
private def vertices41 : Vector code41.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code41.extra 3))⟩]
private def edges41 : List (code41.Vertex × code41.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code41.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code41.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inl 2)]
private theorem increasing41 : MostafaCompact.increasing (vertices41.toList.map (vertexKey code41)) = true := Eq.refl true
private theorem verticesChecked41 : (letI := codeOrder code41; vertexVector code41.Vertex) = vertices41 :=
  vertexVector_of_increasing code41 vertices41 increasing41
private theorem edgesChecked41 : ((orderedEdges code41) == edges41) = true := Eq.refl true
private theorem adjRaw41 : ((predecessorsFrom code41 vertices41 edges41).toList == adj41.toList) = true := Eq.refl true
private theorem adjChecked41 : (letI := codeOrder code41; indexedPredecessors code41.graph) = adj41 := by
  rw [← predecessorsFrom_eq, verticesChecked41, beq_iff_eq.mp edgesChecked41]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw41)
private theorem checked41 :
    4 * codeD code41 < (Fintype.card code41.Vertex - 6) * codeC code41 :=
  MostafaFinal.strict_of_compact code41 adj41 witness41 scaled41 4
    adjChecked41.symm bfs41 scores41 margin41

private theorem key41 : MostafaFinal.ScoresOn 3 [[17, 288, 292, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code41 [17, 288, 292, 547] (Eq.refl [17, 288, 292, 547]) (by decide) (by decide +kernel) checked41

def keys : List (List ℕ) := [[19, 289, 289, 546],
  [16, 288, 289, 551],
  [16, 288, 290, 550],
  [16, 288, 291, 549],
  [16, 288, 292, 548],
  [16, 288, 293, 547],
  [16, 289, 289, 550],
  [16, 289, 290, 549],
  [16, 289, 291, 548],
  [16, 289, 292, 547],
  [16, 290, 290, 548],
  [16, 290, 291, 547],
  [17, 288, 289, 550],
  [17, 288, 290, 549],
  [17, 288, 291, 548],
  [17, 288, 292, 547]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key26, MostafaFinal.scoresOn_append.mpr
        ⟨key27, MostafaFinal.scoresOn_append.mpr
          ⟨key28, MostafaFinal.scoresOn_append.mpr
            ⟨key29, MostafaFinal.scoresOn_append.mpr
              ⟨key30, MostafaFinal.scoresOn_append.mpr
                ⟨key31, MostafaFinal.scoresOn_append.mpr
                  ⟨key32, MostafaFinal.scoresOn_append.mpr
                    ⟨key33, MostafaFinal.scoresOn_append.mpr
                      ⟨key34, MostafaFinal.scoresOn_append.mpr
                        ⟨key35, MostafaFinal.scoresOn_append.mpr
                          ⟨key36, MostafaFinal.scoresOn_append.mpr
                            ⟨key37, MostafaFinal.scoresOn_append.mpr
                              ⟨key38, MostafaFinal.scoresOn_append.mpr
                                ⟨key39, MostafaFinal.scoresOn_append.mpr
                                  ⟨key40, key41⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At26N16
