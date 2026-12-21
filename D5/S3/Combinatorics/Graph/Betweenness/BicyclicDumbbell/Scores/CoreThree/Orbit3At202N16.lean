/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At202N16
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
namespace Orbit3At202N16

private def code202 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 5, 0, 5].get⟩
private def adj202 : Vector (List (Fin 13)) 13 := #v[[2], [2, 3, 11], [0, 1, 7, 12], [1, 4], [3, 5], [4, 6], [5, 11], [2, 8], [7, 9], [8, 10], [9, 12], [1, 6], [2, 10]]
private def witness202 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 2), (4, 1)], #v[(5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 4), (6, 2), (2, 1), (5, 2)], #v[(4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (4, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 2)], #v[(4, 2), (4, 2), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (0, 1)]]
private def scaled202 : Vector Nat 13 := #v[0, 148, 172, 50, 22, 8, 22, 50, 22, 8, 22, 50, 50]
private theorem bfs202 : bfsCheck 13 (adjData adj202) (witnessData witness202) = true := Eq.refl true
private theorem scores202 : scoresCheck 13 4 (witnessData witness202) scaled202.toList = true := Eq.refl true
private theorem margin202 : marginCheck 13 (adjData adj202) scaled202.toList = true := Eq.refl true
private def vertices202 : Vector code202.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code202.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code202.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code202.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code202.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code202.extra 1))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code202.extra 3))⟩]
private def edges202 : List (code202.Vertex × code202.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code202.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code202.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code202.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code202.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code202.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code202.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code202.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code202.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code202.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code202.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code202.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code202.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code202.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code202.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code202.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inl 2)]
private theorem increasing202 : MostafaCompact.increasing (vertices202.toList.map (vertexKey code202)) = true := Eq.refl true
private theorem verticesChecked202 : (letI := codeOrder code202; vertexVector code202.Vertex) = vertices202 :=
  vertexVector_of_increasing code202 vertices202 increasing202
private theorem edgesChecked202 : ((orderedEdges code202) == edges202) = true := Eq.refl true
private theorem adjRaw202 : ((predecessorsFrom code202 vertices202 edges202).toList == adj202.toList) = true := Eq.refl true
private theorem adjChecked202 : (letI := codeOrder code202; indexedPredecessors code202.graph) = adj202 := by
  rw [← predecessorsFrom_eq, verticesChecked202, beq_iff_eq.mp edgesChecked202]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw202)
private theorem checked202 :
    4 * codeD code202 < (Fintype.card code202.Vertex - 6) * codeC code202 :=
  MostafaFinal.strict_of_compact code202 adj202 witness202 scaled202 4
    adjChecked202.symm bfs202 scores202 margin202

private theorem key202 : MostafaFinal.ScoresOn 3 [[32, 277, 288, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code202 [32, 277, 288, 549] (Eq.refl [32, 277, 288, 549]) (by decide) (by decide +kernel) checked202


private def code203 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 5, 1, 4].get⟩
private def adj203 : Vector (List (Fin 13)) 13 := #v[[2], [3, 6, 12], [0, 6, 8, 11], [1, 4], [3, 5], [4, 7], [1, 2], [5, 12], [2, 9], [8, 10], [9, 11], [2, 10], [1, 7]]
private def witness203 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 2)], #v[(6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (4, 2), (1, 1), (6, 2), (7, 2), (7, 2), (6, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (3, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1)]]
private def scaled203 : Vector Nat 13 := #v[0, 74, 80, 25, 11, 4, 72, 11, 18, 2, 2, 18, 25]
private theorem bfs203 : bfsCheck 13 (adjData adj203) (witnessData witness203) = true := Eq.refl true
private theorem scores203 : scoresCheck 13 2 (witnessData witness203) scaled203.toList = true := Eq.refl true
private theorem margin203 : marginCheck 13 (adjData adj203) scaled203.toList = true := Eq.refl true
private def vertices203 : Vector code203.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code203.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code203.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code203.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code203.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code203.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code203.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code203.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code203.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code203.extra 1))⟩]
private def edges203 : List (code203.Vertex × code203.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code203.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code203.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code203.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code203.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code203.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code203.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code203.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code203.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code203.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code203.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code203.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code203.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code203.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code203.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code203.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code203.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code203.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code203.extra 3))⟩, Sum.inl 2)]
private theorem increasing203 : MostafaCompact.increasing (vertices203.toList.map (vertexKey code203)) = true := Eq.refl true
private theorem verticesChecked203 : (letI := codeOrder code203; vertexVector code203.Vertex) = vertices203 :=
  vertexVector_of_increasing code203 vertices203 increasing203
private theorem edgesChecked203 : ((orderedEdges code203) == edges203) = true := Eq.refl true
private theorem adjRaw203 : ((predecessorsFrom code203 vertices203 edges203).toList == adj203.toList) = true := Eq.refl true
private theorem adjChecked203 : (letI := codeOrder code203; indexedPredecessors code203.graph) = adj203 := by
  rw [← predecessorsFrom_eq, verticesChecked203, beq_iff_eq.mp edgesChecked203]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw203)
private theorem checked203 :
    4 * codeD code203 < (Fintype.card code203.Vertex - 6) * codeC code203 :=
  MostafaFinal.strict_of_compact code203 adj203 witness203 scaled203 2
    adjChecked203.symm bfs203 scores203 margin203

private theorem key203 : MostafaFinal.ScoresOn 3 [[32, 277, 289, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code203 [32, 277, 289, 548] (Eq.refl [32, 277, 289, 548]) (by decide) (by decide +kernel) checked203


private def code204 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 5, 2, 3].get⟩
private def adj204 : Vector (List (Fin 13)) 13 := #v[[2], [3, 6, 12], [0, 7, 9, 11], [1, 4], [3, 5], [4, 8], [1, 7], [2, 6], [5, 12], [2, 10], [9, 11], [2, 10], [1, 8]]
private def witness204 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (7, 2), (3, 1), (2, 1), (6, 1), (2, 1), (3, 2), (2, 1), (5, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (6, 2), (2, 1), (1, 1), (5, 1), (1, 1), (2, 2), (1, 1), (4, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 2)], #v[(7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (0, 1), (4, 2), (5, 2), (1, 1), (7, 2), (8, 4), (7, 2), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(6, 1), (2, 1), (5, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (6, 1), (7, 2), (6, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (7, 2), (3, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 2), (5, 1)], #v[(3, 2), (5, 2), (2, 2), (6, 2), (7, 2), (8, 4), (4, 2), (3, 2), (7, 2), (1, 1), (0, 1), (1, 1), (6, 2)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (7, 2), (3, 1), (2, 1), (6, 1), (2, 2), (1, 1), (0, 1), (5, 1)], #v[(5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1)]]
private def scaled204 : Vector Nat 13 := #v[0, 148, 142, 50, 22, 8, 144, 140, 22, 20, 2, 20, 50]
private theorem bfs204 : bfsCheck 13 (adjData adj204) (witnessData witness204) = true := Eq.refl true
private theorem scores204 : scoresCheck 13 4 (witnessData witness204) scaled204.toList = true := Eq.refl true
private theorem margin204 : marginCheck 13 (adjData adj204) scaled204.toList = true := Eq.refl true
private def vertices204 : Vector code204.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code204.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code204.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code204.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code204.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code204.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code204.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code204.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code204.extra 1))⟩]
private def edges204 : List (code204.Vertex × code204.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code204.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code204.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code204.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code204.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code204.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code204.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code204.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code204.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code204.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code204.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code204.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code204.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code204.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code204.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code204.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code204.extra 3))⟩, Sum.inl 2)]
private theorem increasing204 : MostafaCompact.increasing (vertices204.toList.map (vertexKey code204)) = true := Eq.refl true
private theorem verticesChecked204 : (letI := codeOrder code204; vertexVector code204.Vertex) = vertices204 :=
  vertexVector_of_increasing code204 vertices204 increasing204
private theorem edgesChecked204 : ((orderedEdges code204) == edges204) = true := Eq.refl true
private theorem adjRaw204 : ((predecessorsFrom code204 vertices204 edges204).toList == adj204.toList) = true := Eq.refl true
private theorem adjChecked204 : (letI := codeOrder code204; indexedPredecessors code204.graph) = adj204 := by
  rw [← predecessorsFrom_eq, verticesChecked204, beq_iff_eq.mp edgesChecked204]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw204)
private theorem checked204 :
    4 * codeD code204 < (Fintype.card code204.Vertex - 6) * codeC code204 :=
  MostafaFinal.strict_of_compact code204 adj204 witness204 scaled204 4
    adjChecked204.symm bfs204 scores204 margin204

private theorem key204 : MostafaFinal.ScoresOn 3 [[32, 277, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code204 [32, 277, 290, 547] (Eq.refl [32, 277, 290, 547]) (by decide) (by decide +kernel) checked204


private def code205 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 6, 0, 4].get⟩
private def adj205 : Vector (List (Fin 13)) 13 := #v[[2], [2, 3, 12], [0, 1, 7, 10], [1, 4], [3, 5], [4, 6], [5, 11], [2, 8], [7, 9], [8, 10], [2, 9], [6, 12], [1, 11]]
private def witness205 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1)], #v[(5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 1)], #v[(5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]
private def scaled205 : Vector Nat 13 := #v[0, 39, 40, 15, 9, 3, 3, 9, 1, 1, 9, 9, 15]
private theorem bfs205 : bfsCheck 13 (adjData adj205) (witnessData witness205) = true := Eq.refl true
private theorem scores205 : scoresCheck 13 1 (witnessData witness205) scaled205.toList = true := Eq.refl true
private theorem margin205 : marginCheck 13 (adjData adj205) scaled205.toList = true := Eq.refl true
private def vertices205 : Vector code205.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code205.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code205.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code205.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code205.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code205.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code205.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code205.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code205.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code205.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code205.extra 1))⟩]
private def edges205 : List (code205.Vertex × code205.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code205.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code205.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code205.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code205.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code205.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code205.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code205.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code205.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code205.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code205.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code205.extra 1))⟩), (Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code205.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code205.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code205.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code205.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code205.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code205.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code205.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code205.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code205.extra 3))⟩, Sum.inl 2)]
private theorem increasing205 : MostafaCompact.increasing (vertices205.toList.map (vertexKey code205)) = true := Eq.refl true
private theorem verticesChecked205 : (letI := codeOrder code205; vertexVector code205.Vertex) = vertices205 :=
  vertexVector_of_increasing code205 vertices205 increasing205
private theorem edgesChecked205 : ((orderedEdges code205) == edges205) = true := Eq.refl true
private theorem adjRaw205 : ((predecessorsFrom code205 vertices205 edges205).toList == adj205.toList) = true := Eq.refl true
private theorem adjChecked205 : (letI := codeOrder code205; indexedPredecessors code205.graph) = adj205 := by
  rw [← predecessorsFrom_eq, verticesChecked205, beq_iff_eq.mp edgesChecked205]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw205)
private theorem checked205 :
    4 * codeD code205 < (Fintype.card code205.Vertex - 6) * codeC code205 :=
  MostafaFinal.strict_of_compact code205 adj205 witness205 scaled205 1
    adjChecked205.symm bfs205 scores205 margin205

private theorem key205 : MostafaFinal.ScoresOn 3 [[32, 278, 288, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code205 [32, 278, 288, 548] (Eq.refl [32, 278, 288, 548]) (by decide) (by decide +kernel) checked205


private def code206 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 6, 1, 3].get⟩
private def adj206 : Vector (List (Fin 13)) 13 := #v[[2], [3, 6, 12], [0, 6, 8, 10], [1, 4], [3, 5], [4, 7], [1, 2], [5, 11], [2, 9], [8, 10], [2, 9], [7, 12], [1, 11]]
private def witness206 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 1), (2, 1), (3, 2), (2, 1), (5, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 1), (1, 1), (2, 2), (1, 1), (4, 1), (3, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1)], #v[(6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 2), (5, 1), (4, 1)], #v[(3, 2), (4, 2), (2, 2), (5, 2), (6, 2), (7, 2), (3, 2), (7, 2), (1, 1), (0, 1), (1, 1), (6, 2), (5, 2)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 1), (2, 2), (1, 1), (0, 1), (5, 1), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1)]]
private def scaled206 : Vector Nat 13 := #v[0, 78, 71, 30, 18, 6, 70, 6, 10, 1, 10, 18, 30]
private theorem bfs206 : bfsCheck 13 (adjData adj206) (witnessData witness206) = true := Eq.refl true
private theorem scores206 : scoresCheck 13 2 (witnessData witness206) scaled206.toList = true := Eq.refl true
private theorem margin206 : marginCheck 13 (adjData adj206) scaled206.toList = true := Eq.refl true
private def vertices206 : Vector code206.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code206.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code206.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code206.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code206.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code206.extra 1))⟩]
private def edges206 : List (code206.Vertex × code206.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code206.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code206.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code206.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code206.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code206.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code206.extra 1))⟩), (Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code206.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code206.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code206.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code206.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code206.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code206.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code206.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code206.extra 3))⟩, Sum.inl 2)]
private theorem increasing206 : MostafaCompact.increasing (vertices206.toList.map (vertexKey code206)) = true := Eq.refl true
private theorem verticesChecked206 : (letI := codeOrder code206; vertexVector code206.Vertex) = vertices206 :=
  vertexVector_of_increasing code206 vertices206 increasing206
private theorem edgesChecked206 : ((orderedEdges code206) == edges206) = true := Eq.refl true
private theorem adjRaw206 : ((predecessorsFrom code206 vertices206 edges206).toList == adj206.toList) = true := Eq.refl true
private theorem adjChecked206 : (letI := codeOrder code206; indexedPredecessors code206.graph) = adj206 := by
  rw [← predecessorsFrom_eq, verticesChecked206, beq_iff_eq.mp edgesChecked206]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw206)
private theorem checked206 :
    4 * codeD code206 < (Fintype.card code206.Vertex - 6) * codeC code206 :=
  MostafaFinal.strict_of_compact code206 adj206 witness206 scaled206 2
    adjChecked206.symm bfs206 scores206 margin206

private theorem key206 : MostafaFinal.ScoresOn 3 [[32, 278, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code206 [32, 278, 289, 547] (Eq.refl [32, 278, 289, 547]) (by decide) (by decide +kernel) checked206


private def code207 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 7, 0, 3].get⟩
private def adj207 : Vector (List (Fin 13)) 13 := #v[[2], [2, 3, 12], [0, 1, 7, 9], [1, 4], [3, 5], [4, 6], [5, 10], [2, 8], [7, 9], [2, 8], [6, 11], [10, 12], [1, 11]]
private def witness207 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (2, 1), (3, 2), (2, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (2, 2), (1, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (6, 2), (7, 4), (6, 2), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (0, 1), (1, 1), (2, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (6, 2), (7, 4), (1, 1), (0, 1), (1, 1), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (2, 2), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (3, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled207 : Vector Nat 13 := #v[0, 158, 142, 68, 48, 28, 18, 20, 2, 20, 28, 48, 68]
private theorem bfs207 : bfsCheck 13 (adjData adj207) (witnessData witness207) = true := Eq.refl true
private theorem scores207 : scoresCheck 13 4 (witnessData witness207) scaled207.toList = true := Eq.refl true
private theorem margin207 : marginCheck 13 (adjData adj207) scaled207.toList = true := Eq.refl true
private def vertices207 : Vector code207.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code207.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code207.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code207.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨1, (⟨6, by decide⟩ : Fin (code207.extra 1))⟩]
private def edges207 : List (code207.Vertex × code207.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code207.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code207.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code207.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code207.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code207.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code207.extra 1))⟩), (Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inr ⟨1, (⟨6, by decide⟩ : Fin (code207.extra 1))⟩), (Sum.inr ⟨1, (⟨6, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code207.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code207.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code207.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code207.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code207.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code207.extra 3))⟩, Sum.inl 2)]
private theorem increasing207 : MostafaCompact.increasing (vertices207.toList.map (vertexKey code207)) = true := Eq.refl true
private theorem verticesChecked207 : (letI := codeOrder code207; vertexVector code207.Vertex) = vertices207 :=
  vertexVector_of_increasing code207 vertices207 increasing207
private theorem edgesChecked207 : ((orderedEdges code207) == edges207) = true := Eq.refl true
private theorem adjRaw207 : ((predecessorsFrom code207 vertices207 edges207).toList == adj207.toList) = true := Eq.refl true
private theorem adjChecked207 : (letI := codeOrder code207; indexedPredecessors code207.graph) = adj207 := by
  rw [← predecessorsFrom_eq, verticesChecked207, beq_iff_eq.mp edgesChecked207]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw207)
private theorem checked207 :
    4 * codeD code207 < (Fintype.card code207.Vertex - 6) * codeC code207 :=
  MostafaFinal.strict_of_compact code207 adj207 witness207 scaled207 4
    adjChecked207.symm bfs207 scores207 margin207

private theorem key207 : MostafaFinal.ScoresOn 3 [[32, 279, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code207 [32, 279, 288, 547] (Eq.refl [32, 279, 288, 547]) (by decide) (by decide +kernel) checked207


private def code208 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 0, 6].get⟩
private def adj208 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 7, 12], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness208 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled208 : Vector Nat 13 := #v[0, 22, 55, 94, 10, 1, 10, 30, 18, 6, 6, 18, 30]
private theorem bfs208 : bfsCheck 13 (adjData adj208) (witnessData witness208) = true := Eq.refl true
private theorem scores208 : scoresCheck 13 2 (witnessData witness208) scaled208.toList = true := Eq.refl true
private theorem margin208 : marginCheck 13 (adjData adj208) scaled208.toList = true := Eq.refl true
private def vertices208 : Vector code208.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code208.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code208.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code208.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code208.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code208.extra 3))⟩]
private def edges208 : List (code208.Vertex × code208.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code208.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code208.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code208.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code208.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code208.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code208.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code208.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code208.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code208.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code208.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code208.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code208.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code208.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code208.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inl 2)]
private theorem increasing208 : MostafaCompact.increasing (vertices208.toList.map (vertexKey code208)) = true := Eq.refl true
private theorem verticesChecked208 : (letI := codeOrder code208; vertexVector code208.Vertex) = vertices208 :=
  vertexVector_of_increasing code208 vertices208 increasing208
private theorem edgesChecked208 : ((orderedEdges code208) == edges208) = true := Eq.refl true
private theorem adjRaw208 : ((predecessorsFrom code208 vertices208 edges208).toList == adj208.toList) = true := Eq.refl true
private theorem adjChecked208 : (letI := codeOrder code208; indexedPredecessors code208.graph) = adj208 := by
  rw [← predecessorsFrom_eq, verticesChecked208, beq_iff_eq.mp edgesChecked208]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw208)
private theorem checked208 :
    4 * codeD code208 < (Fintype.card code208.Vertex - 6) * codeC code208 :=
  MostafaFinal.strict_of_compact code208 adj208 witness208 scaled208 2
    adjChecked208.symm bfs208 scores208 margin208

private theorem key208 : MostafaFinal.ScoresOn 3 [[33, 275, 288, 550]] :=
  MostafaFinal.scoresOn_singleton_of_serial code208 [33, 275, 288, 550] (Eq.refl [33, 275, 288, 550]) (by decide) (by decide +kernel) checked208


private def code209 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 1, 5].get⟩
private def adj209 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 7, 8, 12], [2, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness209 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled209 : Vector Nat 13 := #v[0, 44, 110, 188, 20, 2, 20, 128, 50, 22, 8, 22, 50]
private theorem bfs209 : bfsCheck 13 (adjData adj209) (witnessData witness209) = true := Eq.refl true
private theorem scores209 : scoresCheck 13 4 (witnessData witness209) scaled209.toList = true := Eq.refl true
private theorem margin209 : marginCheck 13 (adjData adj209) scaled209.toList = true := Eq.refl true
private def vertices209 : Vector code209.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code209.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code209.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code209.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code209.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code209.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code209.extra 3))⟩]
private def edges209 : List (code209.Vertex × code209.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code209.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code209.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code209.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code209.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code209.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code209.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code209.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code209.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code209.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code209.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code209.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code209.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code209.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code209.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code209.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inl 2)]
private theorem increasing209 : MostafaCompact.increasing (vertices209.toList.map (vertexKey code209)) = true := Eq.refl true
private theorem verticesChecked209 : (letI := codeOrder code209; vertexVector code209.Vertex) = vertices209 :=
  vertexVector_of_increasing code209 vertices209 increasing209
private theorem edgesChecked209 : ((orderedEdges code209) == edges209) = true := Eq.refl true
private theorem adjRaw209 : ((predecessorsFrom code209 vertices209 edges209).toList == adj209.toList) = true := Eq.refl true
private theorem adjChecked209 : (letI := codeOrder code209; indexedPredecessors code209.graph) = adj209 := by
  rw [← predecessorsFrom_eq, verticesChecked209, beq_iff_eq.mp edgesChecked209]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw209)
private theorem checked209 :
    4 * codeD code209 < (Fintype.card code209.Vertex - 6) * codeC code209 :=
  MostafaFinal.strict_of_compact code209 adj209 witness209 scaled209 4
    adjChecked209.symm bfs209 scores209 margin209

private theorem key209 : MostafaFinal.ScoresOn 3 [[33, 275, 289, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code209 [33, 275, 289, 549] (Eq.refl [33, 275, 289, 549]) (by decide) (by decide +kernel) checked209


private def code210 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 2, 4].get⟩
private def adj210 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 8, 9, 12], [2, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [10, 12], [3, 11]]
private def witness210 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled210 : Vector Nat 13 := #v[0, 22, 55, 90, 10, 1, 10, 64, 70, 18, 2, 2, 18]
private theorem bfs210 : bfsCheck 13 (adjData adj210) (witnessData witness210) = true := Eq.refl true
private theorem scores210 : scoresCheck 13 2 (witnessData witness210) scaled210.toList = true := Eq.refl true
private theorem margin210 : marginCheck 13 (adjData adj210) scaled210.toList = true := Eq.refl true
private def vertices210 : Vector code210.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code210.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code210.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code210.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code210.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code210.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code210.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code210.extra 3))⟩]
private def edges210 : List (code210.Vertex × code210.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code210.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code210.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code210.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code210.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code210.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code210.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code210.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code210.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code210.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code210.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code210.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code210.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inl 2)]
private theorem increasing210 : MostafaCompact.increasing (vertices210.toList.map (vertexKey code210)) = true := Eq.refl true
private theorem verticesChecked210 : (letI := codeOrder code210; vertexVector code210.Vertex) = vertices210 :=
  vertexVector_of_increasing code210 vertices210 increasing210
private theorem edgesChecked210 : ((orderedEdges code210) == edges210) = true := Eq.refl true
private theorem adjRaw210 : ((predecessorsFrom code210 vertices210 edges210).toList == adj210.toList) = true := Eq.refl true
private theorem adjChecked210 : (letI := codeOrder code210; indexedPredecessors code210.graph) = adj210 := by
  rw [← predecessorsFrom_eq, verticesChecked210, beq_iff_eq.mp edgesChecked210]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw210)
private theorem checked210 :
    4 * codeD code210 < (Fintype.card code210.Vertex - 6) * codeC code210 :=
  MostafaFinal.strict_of_compact code210 adj210 witness210 scaled210 2
    adjChecked210.symm bfs210 scores210 margin210

private theorem key210 : MostafaFinal.ScoresOn 3 [[33, 275, 290, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code210 [33, 275, 290, 548] (Eq.refl [33, 275, 290, 548]) (by decide) (by decide +kernel) checked210


private def code211 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 3, 3].get⟩
private def adj211 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 9, 10, 12], [2, 5], [4, 6], [2, 5], [2, 8], [7, 9], [3, 8], [3, 11], [10, 12], [3, 11]]
private def witness211 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (6, 2), (2, 2), (7, 2), (8, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled211 : Vector Nat 13 := #v[0, 44, 110, 166, 20, 2, 20, 128, 140, 144, 20, 2, 20]
private theorem bfs211 : bfsCheck 13 (adjData adj211) (witnessData witness211) = true := Eq.refl true
private theorem scores211 : scoresCheck 13 4 (witnessData witness211) scaled211.toList = true := Eq.refl true
private theorem margin211 : marginCheck 13 (adjData adj211) scaled211.toList = true := Eq.refl true
private def vertices211 : Vector code211.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code211.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code211.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code211.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code211.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code211.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code211.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code211.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code211.extra 3))⟩]
private def edges211 : List (code211.Vertex × code211.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code211.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code211.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code211.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code211.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code211.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code211.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code211.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code211.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code211.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code211.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code211.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code211.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code211.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code211.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inl 2)]
private theorem increasing211 : MostafaCompact.increasing (vertices211.toList.map (vertexKey code211)) = true := Eq.refl true
private theorem verticesChecked211 : (letI := codeOrder code211; vertexVector code211.Vertex) = vertices211 :=
  vertexVector_of_increasing code211 vertices211 increasing211
private theorem edgesChecked211 : ((orderedEdges code211) == edges211) = true := Eq.refl true
private theorem adjRaw211 : ((predecessorsFrom code211 vertices211 edges211).toList == adj211.toList) = true := Eq.refl true
private theorem adjChecked211 : (letI := codeOrder code211; indexedPredecessors code211.graph) = adj211 := by
  rw [← predecessorsFrom_eq, verticesChecked211, beq_iff_eq.mp edgesChecked211]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw211)
private theorem checked211 :
    4 * codeD code211 < (Fintype.card code211.Vertex - 6) * codeC code211 :=
  MostafaFinal.strict_of_compact code211 adj211 witness211 scaled211 4
    adjChecked211.symm bfs211 scores211 margin211

private theorem key211 : MostafaFinal.ScoresOn 3 [[33, 275, 291, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code211 [33, 275, 291, 547] (Eq.refl [33, 275, 291, 547]) (by decide) (by decide +kernel) checked211


private def code212 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 4, 0, 5].get⟩
private def adj212 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 8, 12], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]
private def witness212 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (4, 2), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled212 : Vector Nat 13 := #v[0, 22, 66, 94, 18, 2, 2, 18, 25, 11, 4, 11, 25]
private theorem bfs212 : bfsCheck 13 (adjData adj212) (witnessData witness212) = true := Eq.refl true
private theorem scores212 : scoresCheck 13 2 (witnessData witness212) scaled212.toList = true := Eq.refl true
private theorem margin212 : marginCheck 13 (adjData adj212) scaled212.toList = true := Eq.refl true
private def vertices212 : Vector code212.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code212.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code212.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code212.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code212.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code212.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code212.extra 3))⟩]
private def edges212 : List (code212.Vertex × code212.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code212.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code212.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code212.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code212.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code212.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code212.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code212.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code212.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code212.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code212.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code212.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code212.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code212.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code212.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code212.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code212.extra 3))⟩, Sum.inl 2)]
private theorem increasing212 : MostafaCompact.increasing (vertices212.toList.map (vertexKey code212)) = true := Eq.refl true
private theorem verticesChecked212 : (letI := codeOrder code212; vertexVector code212.Vertex) = vertices212 :=
  vertexVector_of_increasing code212 vertices212 increasing212
private theorem edgesChecked212 : ((orderedEdges code212) == edges212) = true := Eq.refl true
private theorem adjRaw212 : ((predecessorsFrom code212 vertices212 edges212).toList == adj212.toList) = true := Eq.refl true
private theorem adjChecked212 : (letI := codeOrder code212; indexedPredecessors code212.graph) = adj212 := by
  rw [← predecessorsFrom_eq, verticesChecked212, beq_iff_eq.mp edgesChecked212]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw212)
private theorem checked212 :
    4 * codeD code212 < (Fintype.card code212.Vertex - 6) * codeC code212 :=
  MostafaFinal.strict_of_compact code212 adj212 witness212 scaled212 2
    adjChecked212.symm bfs212 scores212 margin212

private theorem key212 : MostafaFinal.ScoresOn 3 [[33, 276, 288, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code212 [33, 276, 288, 549] (Eq.refl [33, 276, 288, 549]) (by decide) (by decide +kernel) checked212


private def code213 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 4, 1, 4].get⟩
private def adj213 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 8], [1, 7, 9, 12], [2, 5], [4, 6], [5, 8], [2, 3], [2, 6], [3, 10], [9, 11], [10, 12], [3, 11]]
private def witness213 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled213 : Vector Nat 13 := #v[0, 11, 33, 45, 9, 1, 1, 35, 9, 9, 1, 1, 9]
private theorem bfs213 : bfsCheck 13 (adjData adj213) (witnessData witness213) = true := Eq.refl true
private theorem scores213 : scoresCheck 13 1 (witnessData witness213) scaled213.toList = true := Eq.refl true
private theorem margin213 : marginCheck 13 (adjData adj213) scaled213.toList = true := Eq.refl true
private def vertices213 : Vector code213.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code213.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code213.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code213.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code213.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code213.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code213.extra 3))⟩]
private def edges213 : List (code213.Vertex × code213.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code213.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code213.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code213.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code213.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code213.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code213.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code213.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code213.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code213.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code213.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code213.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code213.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code213.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code213.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code213.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code213.extra 3))⟩, Sum.inl 2)]
private theorem increasing213 : MostafaCompact.increasing (vertices213.toList.map (vertexKey code213)) = true := Eq.refl true
private theorem verticesChecked213 : (letI := codeOrder code213; vertexVector code213.Vertex) = vertices213 :=
  vertexVector_of_increasing code213 vertices213 increasing213
private theorem edgesChecked213 : ((orderedEdges code213) == edges213) = true := Eq.refl true
private theorem adjRaw213 : ((predecessorsFrom code213 vertices213 edges213).toList == adj213.toList) = true := Eq.refl true
private theorem adjChecked213 : (letI := codeOrder code213; indexedPredecessors code213.graph) = adj213 := by
  rw [← predecessorsFrom_eq, verticesChecked213, beq_iff_eq.mp edgesChecked213]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw213)
private theorem checked213 :
    4 * codeD code213 < (Fintype.card code213.Vertex - 6) * codeC code213 :=
  MostafaFinal.strict_of_compact code213 adj213 witness213 scaled213 1
    adjChecked213.symm bfs213 scores213 margin213

private theorem key213 : MostafaFinal.ScoresOn 3 [[33, 276, 289, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code213 [33, 276, 289, 548] (Eq.refl [33, 276, 289, 548]) (by decide) (by decide +kernel) checked213


private def code214 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 4, 2, 3].get⟩
private def adj214 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 9], [1, 8, 10, 12], [2, 5], [4, 6], [5, 9], [2, 8], [3, 7], [2, 6], [3, 11], [10, 12], [3, 11]]
private def witness214 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (7, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (5, 2), (2, 2), (6, 2), (7, 2), (7, 2), (4, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled214 : Vector Nat 13 := #v[0, 22, 66, 83, 18, 2, 2, 70, 72, 18, 10, 1, 10]
private theorem bfs214 : bfsCheck 13 (adjData adj214) (witnessData witness214) = true := Eq.refl true
private theorem scores214 : scoresCheck 13 2 (witnessData witness214) scaled214.toList = true := Eq.refl true
private theorem margin214 : marginCheck 13 (adjData adj214) scaled214.toList = true := Eq.refl true
private def vertices214 : Vector code214.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code214.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code214.extra 3))⟩]
private def edges214 : List (code214.Vertex × code214.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code214.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code214.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code214.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code214.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code214.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code214.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code214.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code214.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code214.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code214.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code214.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inl 2)]
private theorem increasing214 : MostafaCompact.increasing (vertices214.toList.map (vertexKey code214)) = true := Eq.refl true
private theorem verticesChecked214 : (letI := codeOrder code214; vertexVector code214.Vertex) = vertices214 :=
  vertexVector_of_increasing code214 vertices214 increasing214
private theorem edgesChecked214 : ((orderedEdges code214) == edges214) = true := Eq.refl true
private theorem adjRaw214 : ((predecessorsFrom code214 vertices214 edges214).toList == adj214.toList) = true := Eq.refl true
private theorem adjChecked214 : (letI := codeOrder code214; indexedPredecessors code214.graph) = adj214 := by
  rw [← predecessorsFrom_eq, verticesChecked214, beq_iff_eq.mp edgesChecked214]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw214)
private theorem checked214 :
    4 * codeD code214 < (Fintype.card code214.Vertex - 6) * codeC code214 :=
  MostafaFinal.strict_of_compact code214 adj214 witness214 scaled214 2
    adjChecked214.symm bfs214 scores214 margin214

private theorem key214 : MostafaFinal.ScoresOn 3 [[33, 276, 290, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code214 [33, 276, 290, 547] (Eq.refl [33, 276, 290, 547]) (by decide) (by decide +kernel) checked214


private def code215 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 5, 0, 4].get⟩
private def adj215 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 12], [1, 2, 8, 11], [2, 5], [4, 6], [5, 7], [6, 12], [3, 9], [8, 10], [9, 11], [3, 10], [2, 7]]
private def witness215 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1)]]
private def scaled215 : Vector Nat 13 := #v[0, 22, 74, 90, 25, 11, 4, 11, 18, 2, 2, 18, 25]
private theorem bfs215 : bfsCheck 13 (adjData adj215) (witnessData witness215) = true := Eq.refl true
private theorem scores215 : scoresCheck 13 2 (witnessData witness215) scaled215.toList = true := Eq.refl true
private theorem margin215 : marginCheck 13 (adjData adj215) scaled215.toList = true := Eq.refl true
private def vertices215 : Vector code215.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code215.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code215.extra 1))⟩]
private def edges215 : List (code215.Vertex × code215.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code215.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code215.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code215.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code215.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code215.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code215.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code215.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code215.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code215.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code215.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code215.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inl 2)]
private theorem increasing215 : MostafaCompact.increasing (vertices215.toList.map (vertexKey code215)) = true := Eq.refl true
private theorem verticesChecked215 : (letI := codeOrder code215; vertexVector code215.Vertex) = vertices215 :=
  vertexVector_of_increasing code215 vertices215 increasing215
private theorem edgesChecked215 : ((orderedEdges code215) == edges215) = true := Eq.refl true
private theorem adjRaw215 : ((predecessorsFrom code215 vertices215 edges215).toList == adj215.toList) = true := Eq.refl true
private theorem adjChecked215 : (letI := codeOrder code215; indexedPredecessors code215.graph) = adj215 := by
  rw [← predecessorsFrom_eq, verticesChecked215, beq_iff_eq.mp edgesChecked215]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw215)
private theorem checked215 :
    4 * codeD code215 < (Fintype.card code215.Vertex - 6) * codeC code215 :=
  MostafaFinal.strict_of_compact code215 adj215 witness215 scaled215 2
    adjChecked215.symm bfs215 scores215 margin215

private theorem key215 : MostafaFinal.ScoresOn 3 [[33, 277, 288, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code215 [33, 277, 288, 548] (Eq.refl [33, 277, 288, 548]) (by decide) (by decide +kernel) checked215


private def code216 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 5, 1, 3].get⟩
private def adj216 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 12], [1, 7, 9, 11], [2, 5], [4, 6], [5, 8], [2, 3], [6, 12], [3, 10], [9, 11], [3, 10], [2, 8]]
private def witness216 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (3, 1), (6, 1), (3, 1), (4, 2), (3, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (2, 1), (3, 2), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (4, 2), (1, 1), (6, 2), (7, 4), (6, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1)], #v[(4, 2), (3, 2), (4, 2), (2, 2), (5, 2), (6, 2), (7, 4), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1)]]
private def scaled216 : Vector Nat 13 := #v[0, 44, 148, 166, 50, 22, 8, 144, 22, 20, 2, 20, 50]
private theorem bfs216 : bfsCheck 13 (adjData adj216) (witnessData witness216) = true := Eq.refl true
private theorem scores216 : scoresCheck 13 4 (witnessData witness216) scaled216.toList = true := Eq.refl true
private theorem margin216 : marginCheck 13 (adjData adj216) scaled216.toList = true := Eq.refl true
private def vertices216 : Vector code216.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code216.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code216.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code216.extra 1))⟩]
private def edges216 : List (code216.Vertex × code216.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code216.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code216.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code216.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code216.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code216.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code216.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code216.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code216.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code216.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code216.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code216.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code216.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inl 2)]
private theorem increasing216 : MostafaCompact.increasing (vertices216.toList.map (vertexKey code216)) = true := Eq.refl true
private theorem verticesChecked216 : (letI := codeOrder code216; vertexVector code216.Vertex) = vertices216 :=
  vertexVector_of_increasing code216 vertices216 increasing216
private theorem edgesChecked216 : ((orderedEdges code216) == edges216) = true := Eq.refl true
private theorem adjRaw216 : ((predecessorsFrom code216 vertices216 edges216).toList == adj216.toList) = true := Eq.refl true
private theorem adjChecked216 : (letI := codeOrder code216; indexedPredecessors code216.graph) = adj216 := by
  rw [← predecessorsFrom_eq, verticesChecked216, beq_iff_eq.mp edgesChecked216]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw216)
private theorem checked216 :
    4 * codeD code216 < (Fintype.card code216.Vertex - 6) * codeC code216 :=
  MostafaFinal.strict_of_compact code216 adj216 witness216 scaled216 4
    adjChecked216.symm bfs216 scores216 margin216

private theorem key216 : MostafaFinal.ScoresOn 3 [[33, 277, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code216 [33, 277, 289, 547] (Eq.refl [33, 277, 289, 547]) (by decide) (by decide +kernel) checked216


private def code217 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 6, 0, 3].get⟩
private def adj217 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 12], [1, 2, 8, 10], [2, 5], [4, 6], [5, 7], [6, 11], [3, 9], [8, 10], [3, 9], [7, 12], [2, 11]]
private def witness217 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (3, 1), (4, 2), (3, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 2), (2, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (6, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]
private def scaled217 : Vector Nat 13 := #v[0, 22, 78, 83, 30, 18, 6, 6, 10, 1, 10, 18, 30]
private theorem bfs217 : bfsCheck 13 (adjData adj217) (witnessData witness217) = true := Eq.refl true
private theorem scores217 : scoresCheck 13 2 (witnessData witness217) scaled217.toList = true := Eq.refl true
private theorem margin217 : marginCheck 13 (adjData adj217) scaled217.toList = true := Eq.refl true
private def vertices217 : Vector code217.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code217.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code217.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code217.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code217.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code217.extra 1))⟩]
private def edges217 : List (code217.Vertex × code217.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code217.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code217.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code217.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code217.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code217.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code217.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code217.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code217.extra 1))⟩), (Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code217.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code217.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code217.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code217.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code217.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code217.extra 3))⟩, Sum.inl 2)]
private theorem increasing217 : MostafaCompact.increasing (vertices217.toList.map (vertexKey code217)) = true := Eq.refl true
private theorem verticesChecked217 : (letI := codeOrder code217; vertexVector code217.Vertex) = vertices217 :=
  vertexVector_of_increasing code217 vertices217 increasing217
private theorem edgesChecked217 : ((orderedEdges code217) == edges217) = true := Eq.refl true
private theorem adjRaw217 : ((predecessorsFrom code217 vertices217 edges217).toList == adj217.toList) = true := Eq.refl true
private theorem adjChecked217 : (letI := codeOrder code217; indexedPredecessors code217.graph) = adj217 := by
  rw [← predecessorsFrom_eq, verticesChecked217, beq_iff_eq.mp edgesChecked217]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw217)
private theorem checked217 :
    4 * codeD code217 < (Fintype.card code217.Vertex - 6) * codeC code217 :=
  MostafaFinal.strict_of_compact code217 adj217 witness217 scaled217 2
    adjChecked217.symm bfs217 scores217 margin217

private theorem key217 : MostafaFinal.ScoresOn 3 [[33, 278, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code217 [33, 278, 288, 547] (Eq.refl [33, 278, 288, 547]) (by decide) (by decide +kernel) checked217

def keys : List (List ℕ) := [[32, 277, 288, 549],
  [32, 277, 289, 548],
  [32, 277, 290, 547],
  [32, 278, 288, 548],
  [32, 278, 289, 547],
  [32, 279, 288, 547],
  [33, 275, 288, 550],
  [33, 275, 289, 549],
  [33, 275, 290, 548],
  [33, 275, 291, 547],
  [33, 276, 288, 549],
  [33, 276, 289, 548],
  [33, 276, 290, 547],
  [33, 277, 288, 548],
  [33, 277, 289, 547],
  [33, 278, 288, 547]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key202, MostafaFinal.scoresOn_append.mpr
        ⟨key203, MostafaFinal.scoresOn_append.mpr
          ⟨key204, MostafaFinal.scoresOn_append.mpr
            ⟨key205, MostafaFinal.scoresOn_append.mpr
              ⟨key206, MostafaFinal.scoresOn_append.mpr
                ⟨key207, MostafaFinal.scoresOn_append.mpr
                  ⟨key208, MostafaFinal.scoresOn_append.mpr
                    ⟨key209, MostafaFinal.scoresOn_append.mpr
                      ⟨key210, MostafaFinal.scoresOn_append.mpr
                        ⟨key211, MostafaFinal.scoresOn_append.mpr
                          ⟨key212, MostafaFinal.scoresOn_append.mpr
                            ⟨key213, MostafaFinal.scoresOn_append.mpr
                              ⟨key214, MostafaFinal.scoresOn_append.mpr
                                ⟨key215, MostafaFinal.scoresOn_append.mpr
                                  ⟨key216, key217⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At202N16
