/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At250N16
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
namespace Orbit3At250N16

private def code250 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[5, 0, 1, 1].get⟩
private def adj250 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 6, 8, 9], [3, 7], [2, 4], [5, 9], [2, 4], [4, 7]]
private def witness250 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (7, 1), (5, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]
private def scaled250 : Vector Nat 10 := #v[0, 16, 1, 28, 37, 36, 0, 40, 0, 40]
private theorem bfs250 : bfsCheck 10 (adjData adj250) (witnessData witness250) = true := Eq.refl true
private theorem scores250 : scoresCheck 10 2 (witnessData witness250) scaled250.toList = true := Eq.refl true
private theorem margin250 : marginCheck 10 (adjData adj250) scaled250.toList = true := Eq.refl true
private def vertices250 : Vector code250.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code250.extra 0))⟩]
private def edges250 : List (code250.Vertex × code250.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩, Sum.inl 2)]
private theorem increasing250 : MostafaCompact.increasing (vertices250.toList.map (vertexKey code250)) = true := Eq.refl true
private theorem verticesChecked250 : (letI := codeOrder code250; vertexVector code250.Vertex) = vertices250 :=
  vertexVector_of_increasing code250 vertices250 increasing250
private theorem edgesChecked250 : ((orderedEdges code250) == edges250) = true := Eq.refl true
private theorem adjRaw250 : ((predecessorsFrom code250 vertices250 edges250).toList == adj250.toList) = true := Eq.refl true
private theorem adjChecked250 : (letI := codeOrder code250; indexedPredecessors code250.graph) = adj250 := by
  rw [← predecessorsFrom_eq, verticesChecked250, beq_iff_eq.mp edgesChecked250]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw250)
private theorem checked250 :
    4 * codeD code250 < (Fintype.card code250.Vertex - 6) * codeC code250 :=
  MostafaFinal.strict_of_compact code250 adj250 witness250 scaled250 2
    adjChecked250.symm bfs250 scores250 margin250

private theorem key250 : MostafaFinal.ScoresOn 3 [[37, 288, 289, 289]] :=
  MostafaFinal.scoresOn_singleton_of_serial code250 [37, 288, 289, 289] (Eq.refl [37, 288, 289, 289]) (by decide) (by decide +kernel) checked250


private def code251 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 1, 7].get⟩
private def adj251 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 4], [0, 1, 3, 10], [1, 2], [1, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]
private def witness251 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled251 : Vector Nat 11 := #v[0, 25, 37, 0, 21, 17, 13, 12, 15, 19, 23]
private theorem bfs251 : bfsCheck 11 (adjData adj251) (witnessData witness251) = true := Eq.refl true
private theorem scores251 : scoresCheck 11 2 (witnessData witness251) scaled251.toList = true := Eq.refl true
private theorem margin251 : marginCheck 11 (adjData adj251) scaled251.toList = true := Eq.refl true
private def vertices251 : Vector code251.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code251.extra 3))⟩]
private def edges251 : List (code251.Vertex × code251.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inl 2)]
private theorem increasing251 : MostafaCompact.increasing (vertices251.toList.map (vertexKey code251)) = true := Eq.refl true
private theorem verticesChecked251 : (letI := codeOrder code251; vertexVector code251.Vertex) = vertices251 :=
  vertexVector_of_increasing code251 vertices251 increasing251
private theorem edgesChecked251 : ((orderedEdges code251) == edges251) = true := Eq.refl true
private theorem adjRaw251 : ((predecessorsFrom code251 vertices251 edges251).toList == adj251.toList) = true := Eq.refl true
private theorem adjChecked251 : (letI := codeOrder code251; indexedPredecessors code251.graph) = adj251 := by
  rw [← predecessorsFrom_eq, verticesChecked251, beq_iff_eq.mp edgesChecked251]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw251)
private theorem checked251 :
    4 * codeD code251 < (Fintype.card code251.Vertex - 6) * codeC code251 :=
  MostafaFinal.strict_of_compact code251 adj251 witness251 scaled251 2
    adjChecked251.symm bfs251 scores251 margin251

private theorem key251 : MostafaFinal.ScoresOn 3 [[32, 288, 289, 295]] :=
  MostafaFinal.scoresOn_singleton_of_serial code251 [32, 288, 289, 295] (Eq.refl [32, 288, 289, 295]) (by decide) (by decide +kernel) checked251


private def code252 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 2, 6].get⟩
private def adj252 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 5], [0, 1, 4, 10], [1, 4], [2, 3], [1, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]
private def witness252 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (3, 1), (4, 2), (4, 1), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 2), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled252 : Vector Nat 11 := #v[0, 92, 128, 11, 14, 60, 42, 29, 32, 48, 66]
private theorem bfs252 : bfsCheck 11 (adjData adj252) (witnessData witness252) = true := Eq.refl true
private theorem scores252 : scoresCheck 11 6 (witnessData witness252) scaled252.toList = true := Eq.refl true
private theorem margin252 : marginCheck 11 (adjData adj252) scaled252.toList = true := Eq.refl true
private def vertices252 : Vector code252.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code252.extra 3))⟩]
private def edges252 : List (code252.Vertex × code252.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inl 2)]
private theorem increasing252 : MostafaCompact.increasing (vertices252.toList.map (vertexKey code252)) = true := Eq.refl true
private theorem verticesChecked252 : (letI := codeOrder code252; vertexVector code252.Vertex) = vertices252 :=
  vertexVector_of_increasing code252 vertices252 increasing252
private theorem edgesChecked252 : ((orderedEdges code252) == edges252) = true := Eq.refl true
private theorem adjRaw252 : ((predecessorsFrom code252 vertices252 edges252).toList == adj252.toList) = true := Eq.refl true
private theorem adjChecked252 : (letI := codeOrder code252; indexedPredecessors code252.graph) = adj252 := by
  rw [← predecessorsFrom_eq, verticesChecked252, beq_iff_eq.mp edgesChecked252]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw252)
private theorem checked252 :
    4 * codeD code252 < (Fintype.card code252.Vertex - 6) * codeC code252 :=
  MostafaFinal.strict_of_compact code252 adj252 witness252 scaled252 6
    adjChecked252.symm bfs252 scores252 margin252

private theorem key252 : MostafaFinal.ScoresOn 3 [[32, 288, 290, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code252 [32, 288, 290, 294] (Eq.refl [32, 288, 290, 294]) (by decide) (by decide +kernel) checked252


private def code253 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 3, 5].get⟩
private def adj253 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 6], [0, 1, 5, 10], [1, 4], [3, 5], [2, 4], [1, 7], [6, 8], [7, 9], [8, 10], [2, 9]]
private def witness253 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled253 : Vector Nat 11 := #v[0, 33, 45, 7, 2, 9, 17, 9, 6, 11, 19]
private theorem bfs253 : bfsCheck 11 (adjData adj253) (witnessData witness253) = true := Eq.refl true
private theorem scores253 : scoresCheck 11 2 (witnessData witness253) scaled253.toList = true := Eq.refl true
private theorem margin253 : marginCheck 11 (adjData adj253) scaled253.toList = true := Eq.refl true
private def vertices253 : Vector code253.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code253.extra 3))⟩]
private def edges253 : List (code253.Vertex × code253.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inl 2)]
private theorem increasing253 : MostafaCompact.increasing (vertices253.toList.map (vertexKey code253)) = true := Eq.refl true
private theorem verticesChecked253 : (letI := codeOrder code253; vertexVector code253.Vertex) = vertices253 :=
  vertexVector_of_increasing code253 vertices253 increasing253
private theorem edgesChecked253 : ((orderedEdges code253) == edges253) = true := Eq.refl true
private theorem adjRaw253 : ((predecessorsFrom code253 vertices253 edges253).toList == adj253.toList) = true := Eq.refl true
private theorem adjChecked253 : (letI := codeOrder code253; indexedPredecessors code253.graph) = adj253 := by
  rw [← predecessorsFrom_eq, verticesChecked253, beq_iff_eq.mp edgesChecked253]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw253)
private theorem checked253 :
    4 * codeD code253 < (Fintype.card code253.Vertex - 6) * codeC code253 :=
  MostafaFinal.strict_of_compact code253 adj253 witness253 scaled253 2
    adjChecked253.symm bfs253 scores253 margin253

private theorem key253 : MostafaFinal.ScoresOn 3 [[32, 288, 291, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code253 [32, 288, 291, 293] (Eq.refl [32, 288, 291, 293]) (by decide) (by decide +kernel) checked253


private def code254 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 4, 4].get⟩
private def adj254 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 7], [0, 1, 6, 10], [1, 4], [3, 5], [4, 6], [2, 5], [1, 8], [7, 9], [8, 10], [2, 9]]
private def witness254 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (2, 1), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 2), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled254 : Vector Nat 11 := #v[0, 104, 140, 39, 17, 20, 45, 39, 17, 20, 45]
private theorem bfs254 : bfsCheck 11 (adjData adj254) (witnessData witness254) = true := Eq.refl true
private theorem scores254 : scoresCheck 11 6 (witnessData witness254) scaled254.toList = true := Eq.refl true
private theorem margin254 : marginCheck 11 (adjData adj254) scaled254.toList = true := Eq.refl true
private def vertices254 : Vector code254.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code254.extra 3))⟩]
private def edges254 : List (code254.Vertex × code254.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code254.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code254.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code254.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code254.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inl 2)]
private theorem increasing254 : MostafaCompact.increasing (vertices254.toList.map (vertexKey code254)) = true := Eq.refl true
private theorem verticesChecked254 : (letI := codeOrder code254; vertexVector code254.Vertex) = vertices254 :=
  vertexVector_of_increasing code254 vertices254 increasing254
private theorem edgesChecked254 : ((orderedEdges code254) == edges254) = true := Eq.refl true
private theorem adjRaw254 : ((predecessorsFrom code254 vertices254 edges254).toList == adj254.toList) = true := Eq.refl true
private theorem adjChecked254 : (letI := codeOrder code254; indexedPredecessors code254.graph) = adj254 := by
  rw [← predecessorsFrom_eq, verticesChecked254, beq_iff_eq.mp edgesChecked254]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw254)
private theorem checked254 :
    4 * codeD code254 < (Fintype.card code254.Vertex - 6) * codeC code254 :=
  MostafaFinal.strict_of_compact code254 adj254 witness254 scaled254 6
    adjChecked254.symm bfs254 scores254 margin254

private theorem key254 : MostafaFinal.ScoresOn 3 [[32, 288, 292, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code254 [32, 288, 292, 292] (Eq.refl [32, 288, 292, 292]) (by decide) (by decide +kernel) checked254


private def code255 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 1, 6].get⟩
private def adj255 : Vector (List (Fin 11)) 11 := #v[[2], [3, 4, 5], [0, 3, 4, 10], [1, 2], [1, 2], [1, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]
private def witness255 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled255 : Vector Nat 11 := #v[0, 23, 37, 9, 9, 18, 14, 12, 14, 18, 22]
private theorem bfs255 : bfsCheck 11 (adjData adj255) (witnessData witness255) = true := Eq.refl true
private theorem scores255 : scoresCheck 11 2 (witnessData witness255) scaled255.toList = true := Eq.refl true
private theorem margin255 : marginCheck 11 (adjData adj255) scaled255.toList = true := Eq.refl true
private def vertices255 : Vector code255.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code255.extra 3))⟩]
private def edges255 : List (code255.Vertex × code255.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inl 2)]
private theorem increasing255 : MostafaCompact.increasing (vertices255.toList.map (vertexKey code255)) = true := Eq.refl true
private theorem verticesChecked255 : (letI := codeOrder code255; vertexVector code255.Vertex) = vertices255 :=
  vertexVector_of_increasing code255 vertices255 increasing255
private theorem edgesChecked255 : ((orderedEdges code255) == edges255) = true := Eq.refl true
private theorem adjRaw255 : ((predecessorsFrom code255 vertices255 edges255).toList == adj255.toList) = true := Eq.refl true
private theorem adjChecked255 : (letI := codeOrder code255; indexedPredecessors code255.graph) = adj255 := by
  rw [← predecessorsFrom_eq, verticesChecked255, beq_iff_eq.mp edgesChecked255]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw255)
private theorem checked255 :
    4 * codeD code255 < (Fintype.card code255.Vertex - 6) * codeC code255 :=
  MostafaFinal.strict_of_compact code255 adj255 witness255 scaled255 2
    adjChecked255.symm bfs255 scores255 margin255

private theorem key255 : MostafaFinal.ScoresOn 3 [[32, 289, 289, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code255 [32, 289, 289, 294] (Eq.refl [32, 289, 289, 294]) (by decide) (by decide +kernel) checked255


private def code256 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 2, 5].get⟩
private def adj256 : Vector (List (Fin 11)) 11 := #v[[2], [3, 4, 6], [0, 3, 5, 10], [1, 2], [1, 5], [2, 4], [1, 7], [6, 8], [7, 9], [8, 10], [2, 9]]
private def witness256 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled256 : Vector Nat 11 := #v[0, 24, 39, 14, 6, 8, 16, 11, 10, 14, 20]
private theorem bfs256 : bfsCheck 11 (adjData adj256) (witnessData witness256) = true := Eq.refl true
private theorem scores256 : scoresCheck 11 2 (witnessData witness256) scaled256.toList = true := Eq.refl true
private theorem margin256 : marginCheck 11 (adjData adj256) scaled256.toList = true := Eq.refl true
private def vertices256 : Vector code256.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code256.extra 3))⟩]
private def edges256 : List (code256.Vertex × code256.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code256.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inl 2)]
private theorem increasing256 : MostafaCompact.increasing (vertices256.toList.map (vertexKey code256)) = true := Eq.refl true
private theorem verticesChecked256 : (letI := codeOrder code256; vertexVector code256.Vertex) = vertices256 :=
  vertexVector_of_increasing code256 vertices256 increasing256
private theorem edgesChecked256 : ((orderedEdges code256) == edges256) = true := Eq.refl true
private theorem adjRaw256 : ((predecessorsFrom code256 vertices256 edges256).toList == adj256.toList) = true := Eq.refl true
private theorem adjChecked256 : (letI := codeOrder code256; indexedPredecessors code256.graph) = adj256 := by
  rw [← predecessorsFrom_eq, verticesChecked256, beq_iff_eq.mp edgesChecked256]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw256)
private theorem checked256 :
    4 * codeD code256 < (Fintype.card code256.Vertex - 6) * codeC code256 :=
  MostafaFinal.strict_of_compact code256 adj256 witness256 scaled256 2
    adjChecked256.symm bfs256 scores256 margin256

private theorem key256 : MostafaFinal.ScoresOn 3 [[32, 289, 290, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code256 [32, 289, 290, 293] (Eq.refl [32, 289, 290, 293]) (by decide) (by decide +kernel) checked256


private def code257 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 3, 4].get⟩
private def adj257 : Vector (List (Fin 11)) 11 := #v[[2], [3, 4, 7], [0, 3, 6, 10], [1, 2], [1, 5], [4, 6], [2, 5], [1, 8], [7, 9], [8, 10], [2, 9]]
private def witness257 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled257 : Vector Nat 11 := #v[0, 26, 41, 15, 9, 7, 12, 12, 8, 10, 16]
private theorem bfs257 : bfsCheck 11 (adjData adj257) (witnessData witness257) = true := Eq.refl true
private theorem scores257 : scoresCheck 11 2 (witnessData witness257) scaled257.toList = true := Eq.refl true
private theorem margin257 : marginCheck 11 (adjData adj257) scaled257.toList = true := Eq.refl true
private def vertices257 : Vector code257.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code257.extra 3))⟩]
private def edges257 : List (code257.Vertex × code257.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code257.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code257.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inl 2)]
private theorem increasing257 : MostafaCompact.increasing (vertices257.toList.map (vertexKey code257)) = true := Eq.refl true
private theorem verticesChecked257 : (letI := codeOrder code257; vertexVector code257.Vertex) = vertices257 :=
  vertexVector_of_increasing code257 vertices257 increasing257
private theorem edgesChecked257 : ((orderedEdges code257) == edges257) = true := Eq.refl true
private theorem adjRaw257 : ((predecessorsFrom code257 vertices257 edges257).toList == adj257.toList) = true := Eq.refl true
private theorem adjChecked257 : (letI := codeOrder code257; indexedPredecessors code257.graph) = adj257 := by
  rw [← predecessorsFrom_eq, verticesChecked257, beq_iff_eq.mp edgesChecked257]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw257)
private theorem checked257 :
    4 * codeD code257 < (Fintype.card code257.Vertex - 6) * codeC code257 :=
  MostafaFinal.strict_of_compact code257 adj257 witness257 scaled257 2
    adjChecked257.symm bfs257 scores257 margin257

private theorem key257 : MostafaFinal.ScoresOn 3 [[32, 289, 291, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code257 [32, 289, 291, 292] (Eq.refl [32, 289, 291, 292]) (by decide) (by decide +kernel) checked257


private def code258 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 2, 2, 4].get⟩
private def adj258 : Vector (List (Fin 11)) 11 := #v[[2], [3, 5, 7], [0, 4, 6, 10], [1, 4], [2, 3], [1, 6], [2, 5], [1, 8], [7, 9], [8, 10], [2, 9]]
private def witness258 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 3), (1, 1), (4, 3), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 3), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled258 : Vector Nat 11 := #v[0, 68, 118, 30, 36, 30, 36, 38, 30, 36, 52]
private theorem bfs258 : bfsCheck 11 (adjData adj258) (witnessData witness258) = true := Eq.refl true
private theorem scores258 : scoresCheck 11 6 (witnessData witness258) scaled258.toList = true := Eq.refl true
private theorem margin258 : marginCheck 11 (adjData adj258) scaled258.toList = true := Eq.refl true
private def vertices258 : Vector code258.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code258.extra 3))⟩]
private def edges258 : List (code258.Vertex × code258.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code258.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code258.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inl 2)]
private theorem increasing258 : MostafaCompact.increasing (vertices258.toList.map (vertexKey code258)) = true := Eq.refl true
private theorem verticesChecked258 : (letI := codeOrder code258; vertexVector code258.Vertex) = vertices258 :=
  vertexVector_of_increasing code258 vertices258 increasing258
private theorem edgesChecked258 : ((orderedEdges code258) == edges258) = true := Eq.refl true
private theorem adjRaw258 : ((predecessorsFrom code258 vertices258 edges258).toList == adj258.toList) = true := Eq.refl true
private theorem adjChecked258 : (letI := codeOrder code258; indexedPredecessors code258.graph) = adj258 := by
  rw [← predecessorsFrom_eq, verticesChecked258, beq_iff_eq.mp edgesChecked258]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw258)
private theorem checked258 :
    4 * codeD code258 < (Fintype.card code258.Vertex - 6) * codeC code258 :=
  MostafaFinal.strict_of_compact code258 adj258 witness258 scaled258 6
    adjChecked258.symm bfs258 scores258 margin258

private theorem key258 : MostafaFinal.ScoresOn 3 [[32, 290, 290, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code258 [32, 290, 290, 292] (Eq.refl [32, 290, 290, 292]) (by decide) (by decide +kernel) checked258


private def code259 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 2, 3, 3].get⟩
private def adj259 : Vector (List (Fin 11)) 11 := #v[[2], [3, 5, 8], [0, 4, 7, 10], [1, 4], [2, 3], [1, 6], [5, 7], [2, 6], [1, 9], [8, 10], [2, 9]]
private def witness259 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled259 : Vector Nat 11 := #v[0, 21, 39, 10, 12, 10, 10, 14, 10, 10, 14]
private theorem bfs259 : bfsCheck 11 (adjData adj259) (witnessData witness259) = true := Eq.refl true
private theorem scores259 : scoresCheck 11 2 (witnessData witness259) scaled259.toList = true := Eq.refl true
private theorem margin259 : marginCheck 11 (adjData adj259) scaled259.toList = true := Eq.refl true
private def vertices259 : Vector code259.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩]
private def edges259 : List (code259.Vertex × code259.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code259.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code259.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code259.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inl 2)]
private theorem increasing259 : MostafaCompact.increasing (vertices259.toList.map (vertexKey code259)) = true := Eq.refl true
private theorem verticesChecked259 : (letI := codeOrder code259; vertexVector code259.Vertex) = vertices259 :=
  vertexVector_of_increasing code259 vertices259 increasing259
private theorem edgesChecked259 : ((orderedEdges code259) == edges259) = true := Eq.refl true
private theorem adjRaw259 : ((predecessorsFrom code259 vertices259 edges259).toList == adj259.toList) = true := Eq.refl true
private theorem adjChecked259 : (letI := codeOrder code259; indexedPredecessors code259.graph) = adj259 := by
  rw [← predecessorsFrom_eq, verticesChecked259, beq_iff_eq.mp edgesChecked259]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw259)
private theorem checked259 :
    4 * codeD code259 < (Fintype.card code259.Vertex - 6) * codeC code259 :=
  MostafaFinal.strict_of_compact code259 adj259 witness259 scaled259 2
    adjChecked259.symm bfs259 scores259 margin259

private theorem key259 : MostafaFinal.ScoresOn 3 [[32, 290, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code259 [32, 290, 291, 291] (Eq.refl [32, 290, 291, 291]) (by decide) (by decide +kernel) checked259


private def code260 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 1, 6].get⟩
private def adj260 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2, 4, 10], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [3, 9]]
private def witness260 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled260 : Vector Nat 11 := #v[0, 18, 25, 47, 0, 19, 13, 9, 11, 17, 23]
private theorem bfs260 : bfsCheck 11 (adjData adj260) (witnessData witness260) = true := Eq.refl true
private theorem scores260 : scoresCheck 11 2 (witnessData witness260) scaled260.toList = true := Eq.refl true
private theorem margin260 : marginCheck 11 (adjData adj260) scaled260.toList = true := Eq.refl true
private def vertices260 : Vector code260.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code260.extra 3))⟩]
private def edges260 : List (code260.Vertex × code260.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inl 2)]
private theorem increasing260 : MostafaCompact.increasing (vertices260.toList.map (vertexKey code260)) = true := Eq.refl true
private theorem verticesChecked260 : (letI := codeOrder code260; vertexVector code260.Vertex) = vertices260 :=
  vertexVector_of_increasing code260 vertices260 increasing260
private theorem edgesChecked260 : ((orderedEdges code260) == edges260) = true := Eq.refl true
private theorem adjRaw260 : ((predecessorsFrom code260 vertices260 edges260).toList == adj260.toList) = true := Eq.refl true
private theorem adjChecked260 : (letI := codeOrder code260; indexedPredecessors code260.graph) = adj260 := by
  rw [← predecessorsFrom_eq, verticesChecked260, beq_iff_eq.mp edgesChecked260]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw260)
private theorem checked260 :
    4 * codeD code260 < (Fintype.card code260.Vertex - 6) * codeC code260 :=
  MostafaFinal.strict_of_compact code260 adj260 witness260 scaled260 2
    adjChecked260.symm bfs260 scores260 margin260

private theorem key260 : MostafaFinal.ScoresOn 3 [[33, 288, 289, 294]] :=
  MostafaFinal.scoresOn_singleton_of_serial code260 [33, 288, 289, 294] (Eq.refl [33, 288, 289, 294]) (by decide) (by decide +kernel) checked260


private def code261 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 2, 5].get⟩
private def adj261 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 5, 10], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9]]
private def witness261 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled261 : Vector Nat 11 := #v[0, 18, 29, 51, 3, 5, 16, 8, 6, 12, 20]
private theorem bfs261 : bfsCheck 11 (adjData adj261) (witnessData witness261) = true := Eq.refl true
private theorem scores261 : scoresCheck 11 2 (witnessData witness261) scaled261.toList = true := Eq.refl true
private theorem margin261 : marginCheck 11 (adjData adj261) scaled261.toList = true := Eq.refl true
private def vertices261 : Vector code261.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code261.extra 3))⟩]
private def edges261 : List (code261.Vertex × code261.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inl 2)]
private theorem increasing261 : MostafaCompact.increasing (vertices261.toList.map (vertexKey code261)) = true := Eq.refl true
private theorem verticesChecked261 : (letI := codeOrder code261; vertexVector code261.Vertex) = vertices261 :=
  vertexVector_of_increasing code261 vertices261 increasing261
private theorem edgesChecked261 : ((orderedEdges code261) == edges261) = true := Eq.refl true
private theorem adjRaw261 : ((predecessorsFrom code261 vertices261 edges261).toList == adj261.toList) = true := Eq.refl true
private theorem adjChecked261 : (letI := codeOrder code261; indexedPredecessors code261.graph) = adj261 := by
  rw [← predecessorsFrom_eq, verticesChecked261, beq_iff_eq.mp edgesChecked261]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw261)
private theorem checked261 :
    4 * codeD code261 < (Fintype.card code261.Vertex - 6) * codeC code261 :=
  MostafaFinal.strict_of_compact code261 adj261 witness261 scaled261 2
    adjChecked261.symm bfs261 scores261 margin261

private theorem key261 : MostafaFinal.ScoresOn 3 [[33, 288, 290, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code261 [33, 288, 290, 293] (Eq.refl [33, 288, 290, 293]) (by decide) (by decide +kernel) checked261


private def code262 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 3, 4].get⟩
private def adj262 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 6, 10], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [3, 9]]
private def witness262 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled262 : Vector Nat 11 := #v[0, 18, 31, 53, 6, 2, 10, 12, 5, 7, 16]
private theorem bfs262 : bfsCheck 11 (adjData adj262) (witnessData witness262) = true := Eq.refl true
private theorem scores262 : scoresCheck 11 2 (witnessData witness262) scaled262.toList = true := Eq.refl true
private theorem margin262 : marginCheck 11 (adjData adj262) scaled262.toList = true := Eq.refl true
private def vertices262 : Vector code262.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code262.extra 3))⟩]
private def edges262 : List (code262.Vertex × code262.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code262.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inl 2)]
private theorem increasing262 : MostafaCompact.increasing (vertices262.toList.map (vertexKey code262)) = true := Eq.refl true
private theorem verticesChecked262 : (letI := codeOrder code262; vertexVector code262.Vertex) = vertices262 :=
  vertexVector_of_increasing code262 vertices262 increasing262
private theorem edgesChecked262 : ((orderedEdges code262) == edges262) = true := Eq.refl true
private theorem adjRaw262 : ((predecessorsFrom code262 vertices262 edges262).toList == adj262.toList) = true := Eq.refl true
private theorem adjChecked262 : (letI := codeOrder code262; indexedPredecessors code262.graph) = adj262 := by
  rw [← predecessorsFrom_eq, verticesChecked262, beq_iff_eq.mp edgesChecked262]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw262)
private theorem checked262 :
    4 * codeD code262 < (Fintype.card code262.Vertex - 6) * codeC code262 :=
  MostafaFinal.strict_of_compact code262 adj262 witness262 scaled262 2
    adjChecked262.symm bfs262 scores262 margin262

private theorem key262 : MostafaFinal.ScoresOn 3 [[33, 288, 291, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code262 [33, 288, 291, 292] (Eq.refl [33, 288, 291, 292]) (by decide) (by decide +kernel) checked262


private def code263 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 1, 5].get⟩
private def adj263 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 4, 5, 10], [2, 3], [2, 3], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9]]
private def witness263 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(6, 3), (5, 3), (2, 1), (4, 3), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled263 : Vector Nat 11 := #v[0, 54, 67, 143, 31, 31, 44, 28, 28, 44, 64]
private theorem bfs263 : bfsCheck 11 (adjData adj263) (witnessData witness263) = true := Eq.refl true
private theorem scores263 : scoresCheck 11 6 (witnessData witness263) scaled263.toList = true := Eq.refl true
private theorem margin263 : marginCheck 11 (adjData adj263) scaled263.toList = true := Eq.refl true
private def vertices263 : Vector code263.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code263.extra 3))⟩]
private def edges263 : List (code263.Vertex × code263.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inl 2)]
private theorem increasing263 : MostafaCompact.increasing (vertices263.toList.map (vertexKey code263)) = true := Eq.refl true
private theorem verticesChecked263 : (letI := codeOrder code263; vertexVector code263.Vertex) = vertices263 :=
  vertexVector_of_increasing code263 vertices263 increasing263
private theorem edgesChecked263 : ((orderedEdges code263) == edges263) = true := Eq.refl true
private theorem adjRaw263 : ((predecessorsFrom code263 vertices263 edges263).toList == adj263.toList) = true := Eq.refl true
private theorem adjChecked263 : (letI := codeOrder code263; indexedPredecessors code263.graph) = adj263 := by
  rw [← predecessorsFrom_eq, verticesChecked263, beq_iff_eq.mp edgesChecked263]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw263)
private theorem checked263 :
    4 * codeD code263 < (Fintype.card code263.Vertex - 6) * codeC code263 :=
  MostafaFinal.strict_of_compact code263 adj263 witness263 scaled263 6
    adjChecked263.symm bfs263 scores263 margin263

private theorem key263 : MostafaFinal.ScoresOn 3 [[33, 289, 289, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code263 [33, 289, 289, 293] (Eq.refl [33, 289, 289, 293]) (by decide) (by decide +kernel) checked263


private def code264 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 2, 4].get⟩
private def adj264 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 7], [1, 4, 6, 10], [2, 3], [2, 6], [3, 5], [2, 8], [7, 9], [8, 10], [3, 9]]
private def witness264 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled264 : Vector Nat 11 := #v[0, 18, 20, 48, 14, 5, 9, 10, 7, 11, 18]
private theorem bfs264 : bfsCheck 11 (adjData adj264) (witnessData witness264) = true := Eq.refl true
private theorem scores264 : scoresCheck 11 2 (witnessData witness264) scaled264.toList = true := Eq.refl true
private theorem margin264 : marginCheck 11 (adjData adj264) scaled264.toList = true := Eq.refl true
private def vertices264 : Vector code264.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code264.extra 3))⟩]
private def edges264 : List (code264.Vertex × code264.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code264.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code264.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code264.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code264.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inl 2)]
private theorem increasing264 : MostafaCompact.increasing (vertices264.toList.map (vertexKey code264)) = true := Eq.refl true
private theorem verticesChecked264 : (letI := codeOrder code264; vertexVector code264.Vertex) = vertices264 :=
  vertexVector_of_increasing code264 vertices264 increasing264
private theorem edgesChecked264 : ((orderedEdges code264) == edges264) = true := Eq.refl true
private theorem adjRaw264 : ((predecessorsFrom code264 vertices264 edges264).toList == adj264.toList) = true := Eq.refl true
private theorem adjChecked264 : (letI := codeOrder code264; indexedPredecessors code264.graph) = adj264 := by
  rw [← predecessorsFrom_eq, verticesChecked264, beq_iff_eq.mp edgesChecked264]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw264)
private theorem checked264 :
    4 * codeD code264 < (Fintype.card code264.Vertex - 6) * codeC code264 :=
  MostafaFinal.strict_of_compact code264 adj264 witness264 scaled264 2
    adjChecked264.symm bfs264 scores264 margin264

private theorem key264 : MostafaFinal.ScoresOn 3 [[33, 289, 290, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code264 [33, 289, 290, 292] (Eq.refl [33, 289, 290, 292]) (by decide) (by decide +kernel) checked264


private def code265 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 3, 3].get⟩
private def adj265 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 8], [1, 4, 7, 10], [2, 3], [2, 6], [5, 7], [3, 6], [2, 9], [8, 10], [3, 9]]
private def witness265 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled265 : Vector Nat 11 := #v[0, 54, 65, 149, 46, 23, 22, 41, 23, 22, 41]
private theorem bfs265 : bfsCheck 11 (adjData adj265) (witnessData witness265) = true := Eq.refl true
private theorem scores265 : scoresCheck 11 6 (witnessData witness265) scaled265.toList = true := Eq.refl true
private theorem margin265 : marginCheck 11 (adjData adj265) scaled265.toList = true := Eq.refl true
private def vertices265 : Vector code265.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code265.extra 3))⟩]
private def edges265 : List (code265.Vertex × code265.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code265.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code265.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inl 2)]
private theorem increasing265 : MostafaCompact.increasing (vertices265.toList.map (vertexKey code265)) = true := Eq.refl true
private theorem verticesChecked265 : (letI := codeOrder code265; vertexVector code265.Vertex) = vertices265 :=
  vertexVector_of_increasing code265 vertices265 increasing265
private theorem edgesChecked265 : ((orderedEdges code265) == edges265) = true := Eq.refl true
private theorem adjRaw265 : ((predecessorsFrom code265 vertices265 edges265).toList == adj265.toList) = true := Eq.refl true
private theorem adjChecked265 : (letI := codeOrder code265; indexedPredecessors code265.graph) = adj265 := by
  rw [← predecessorsFrom_eq, verticesChecked265, beq_iff_eq.mp edgesChecked265]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw265)
private theorem checked265 :
    4 * codeD code265 < (Fintype.card code265.Vertex - 6) * codeC code265 :=
  MostafaFinal.strict_of_compact code265 adj265 witness265 scaled265 6
    adjChecked265.symm bfs265 scores265 margin265

private theorem key265 : MostafaFinal.ScoresOn 3 [[33, 289, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code265 [33, 289, 291, 291] (Eq.refl [33, 289, 291, 291]) (by decide) (by decide +kernel) checked265

def keys : List (List ℕ) := [[37, 288, 289, 289],
  [32, 288, 289, 295],
  [32, 288, 290, 294],
  [32, 288, 291, 293],
  [32, 288, 292, 292],
  [32, 289, 289, 294],
  [32, 289, 290, 293],
  [32, 289, 291, 292],
  [32, 290, 290, 292],
  [32, 290, 291, 291],
  [33, 288, 289, 294],
  [33, 288, 290, 293],
  [33, 288, 291, 292],
  [33, 289, 289, 293],
  [33, 289, 290, 292],
  [33, 289, 291, 291]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key250, MostafaFinal.scoresOn_append.mpr
        ⟨key251, MostafaFinal.scoresOn_append.mpr
          ⟨key252, MostafaFinal.scoresOn_append.mpr
            ⟨key253, MostafaFinal.scoresOn_append.mpr
              ⟨key254, MostafaFinal.scoresOn_append.mpr
                ⟨key255, MostafaFinal.scoresOn_append.mpr
                  ⟨key256, MostafaFinal.scoresOn_append.mpr
                    ⟨key257, MostafaFinal.scoresOn_append.mpr
                      ⟨key258, MostafaFinal.scoresOn_append.mpr
                        ⟨key259, MostafaFinal.scoresOn_append.mpr
                          ⟨key260, MostafaFinal.scoresOn_append.mpr
                            ⟨key261, MostafaFinal.scoresOn_append.mpr
                              ⟨key262, MostafaFinal.scoresOn_append.mpr
                                ⟨key263, MostafaFinal.scoresOn_append.mpr
                                  ⟨key264, key265⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At250N16
