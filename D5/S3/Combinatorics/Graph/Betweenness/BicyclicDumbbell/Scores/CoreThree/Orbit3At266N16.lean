/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At266N16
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
namespace Orbit3At266N16

private def code266 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 2, 2, 3].get⟩
private def adj266 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 8], [1, 5, 7, 10], [2, 5], [3, 4], [2, 7], [3, 6], [2, 9], [8, 10], [3, 9]]
private def witness266 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled266 : Vector Nat 11 := #v[0, 18, 16, 48, 8, 12, 8, 12, 8, 10, 16]
private theorem bfs266 : bfsCheck 11 (adjData adj266) (witnessData witness266) = true := Eq.refl true
private theorem scores266 : scoresCheck 11 2 (witnessData witness266) scaled266.toList = true := Eq.refl true
private theorem margin266 : marginCheck 11 (adjData adj266) scaled266.toList = true := Eq.refl true
private def vertices266 : Vector code266.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code266.extra 3))⟩]
private def edges266 : List (code266.Vertex × code266.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code266.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code266.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inl 2)]
private theorem increasing266 : MostafaCompact.increasing (vertices266.toList.map (vertexKey code266)) = true := Eq.refl true
private theorem verticesChecked266 : (letI := codeOrder code266; vertexVector code266.Vertex) = vertices266 :=
  vertexVector_of_increasing code266 vertices266 increasing266
private theorem edgesChecked266 : ((orderedEdges code266) == edges266) = true := Eq.refl true
private theorem adjRaw266 : ((predecessorsFrom code266 vertices266 edges266).toList == adj266.toList) = true := Eq.refl true
private theorem adjChecked266 : (letI := codeOrder code266; indexedPredecessors code266.graph) = adj266 := by
  rw [← predecessorsFrom_eq, verticesChecked266, beq_iff_eq.mp edgesChecked266]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw266)
private theorem checked266 :
    4 * codeD code266 < (Fintype.card code266.Vertex - 6) * codeC code266 :=
  MostafaFinal.strict_of_compact code266 adj266 witness266 scaled266 2
    adjChecked266.symm bfs266 scores266 margin266

private theorem key266 : MostafaFinal.ScoresOn 3 [[33, 290, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code266 [33, 290, 290, 291] (Eq.refl [33, 290, 290, 291]) (by decide) (by decide +kernel) checked266


private def code267 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 1, 5].get⟩
private def adj267 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 4], [2, 3, 5, 10], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [4, 9]]
private def witness267 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled267 : Vector Nat 11 := #v[0, 18, 23, 32, 53, 0, 15, 7, 6, 13, 21]
private theorem bfs267 : bfsCheck 11 (adjData adj267) (witnessData witness267) = true := Eq.refl true
private theorem scores267 : scoresCheck 11 2 (witnessData witness267) scaled267.toList = true := Eq.refl true
private theorem margin267 : marginCheck 11 (adjData adj267) scaled267.toList = true := Eq.refl true
private def vertices267 : Vector code267.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code267.extra 3))⟩]
private def edges267 : List (code267.Vertex × code267.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code267.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code267.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code267.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code267.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code267.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code267.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inl 2)]
private theorem increasing267 : MostafaCompact.increasing (vertices267.toList.map (vertexKey code267)) = true := Eq.refl true
private theorem verticesChecked267 : (letI := codeOrder code267; vertexVector code267.Vertex) = vertices267 :=
  vertexVector_of_increasing code267 vertices267 increasing267
private theorem edgesChecked267 : ((orderedEdges code267) == edges267) = true := Eq.refl true
private theorem adjRaw267 : ((predecessorsFrom code267 vertices267 edges267).toList == adj267.toList) = true := Eq.refl true
private theorem adjChecked267 : (letI := codeOrder code267; indexedPredecessors code267.graph) = adj267 := by
  rw [← predecessorsFrom_eq, verticesChecked267, beq_iff_eq.mp edgesChecked267]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw267)
private theorem checked267 :
    4 * codeD code267 < (Fintype.card code267.Vertex - 6) * codeC code267 :=
  MostafaFinal.strict_of_compact code267 adj267 witness267 scaled267 2
    adjChecked267.symm bfs267 scores267 margin267

private theorem key267 : MostafaFinal.ScoresOn 3 [[34, 288, 289, 293]] :=
  MostafaFinal.scoresOn_singleton_of_serial code267 [34, 288, 289, 293] (Eq.refl [34, 288, 289, 293]) (by decide) (by decide +kernel) checked267


private def code268 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 2, 4].get⟩
private def adj268 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 6, 10], [2, 6], [4, 5], [2, 8], [7, 9], [8, 10], [4, 9]]
private def witness268 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 2), (3, 1), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled268 : Vector Nat 11 := #v[0, 54, 80, 96, 170, 8, 17, 33, 14, 23, 51]
private theorem bfs268 : bfsCheck 11 (adjData adj268) (witnessData witness268) = true := Eq.refl true
private theorem scores268 : scoresCheck 11 6 (witnessData witness268) scaled268.toList = true := Eq.refl true
private theorem margin268 : marginCheck 11 (adjData adj268) scaled268.toList = true := Eq.refl true
private def vertices268 : Vector code268.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code268.extra 3))⟩]
private def edges268 : List (code268.Vertex × code268.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code268.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code268.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code268.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code268.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inl 2)]
private theorem increasing268 : MostafaCompact.increasing (vertices268.toList.map (vertexKey code268)) = true := Eq.refl true
private theorem verticesChecked268 : (letI := codeOrder code268; vertexVector code268.Vertex) = vertices268 :=
  vertexVector_of_increasing code268 vertices268 increasing268
private theorem edgesChecked268 : ((orderedEdges code268) == edges268) = true := Eq.refl true
private theorem adjRaw268 : ((predecessorsFrom code268 vertices268 edges268).toList == adj268.toList) = true := Eq.refl true
private theorem adjChecked268 : (letI := codeOrder code268; indexedPredecessors code268.graph) = adj268 := by
  rw [← predecessorsFrom_eq, verticesChecked268, beq_iff_eq.mp edgesChecked268]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw268)
private theorem checked268 :
    4 * codeD code268 < (Fintype.card code268.Vertex - 6) * codeC code268 :=
  MostafaFinal.strict_of_compact code268 adj268 witness268 scaled268 6
    adjChecked268.symm bfs268 scores268 margin268

private theorem key268 : MostafaFinal.ScoresOn 3 [[34, 288, 290, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code268 [34, 288, 290, 292] (Eq.refl [34, 288, 290, 292]) (by decide) (by decide +kernel) checked268


private def code269 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 3, 3].get⟩
private def adj269 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 8], [1, 4], [2, 3, 7, 10], [2, 6], [5, 7], [4, 6], [2, 9], [8, 10], [4, 9]]
private def witness269 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled269 : Vector Nat 11 := #v[0, 18, 27, 32, 57, 5, 2, 11, 5, 2, 11]
private theorem bfs269 : bfsCheck 11 (adjData adj269) (witnessData witness269) = true := Eq.refl true
private theorem scores269 : scoresCheck 11 2 (witnessData witness269) scaled269.toList = true := Eq.refl true
private theorem margin269 : marginCheck 11 (adjData adj269) scaled269.toList = true := Eq.refl true
private def vertices269 : Vector code269.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code269.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code269.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code269.extra 3))⟩]
private def edges269 : List (code269.Vertex × code269.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code269.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code269.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code269.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code269.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code269.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code269.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code269.extra 3))⟩, Sum.inl 2)]
private theorem increasing269 : MostafaCompact.increasing (vertices269.toList.map (vertexKey code269)) = true := Eq.refl true
private theorem verticesChecked269 : (letI := codeOrder code269; vertexVector code269.Vertex) = vertices269 :=
  vertexVector_of_increasing code269 vertices269 increasing269
private theorem edgesChecked269 : ((orderedEdges code269) == edges269) = true := Eq.refl true
private theorem adjRaw269 : ((predecessorsFrom code269 vertices269 edges269).toList == adj269.toList) = true := Eq.refl true
private theorem adjChecked269 : (letI := codeOrder code269; indexedPredecessors code269.graph) = adj269 := by
  rw [← predecessorsFrom_eq, verticesChecked269, beq_iff_eq.mp edgesChecked269]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw269)
private theorem checked269 :
    4 * codeD code269 < (Fintype.card code269.Vertex - 6) * codeC code269 :=
  MostafaFinal.strict_of_compact code269 adj269 witness269 scaled269 2
    adjChecked269.symm bfs269 scores269 margin269

private theorem key269 : MostafaFinal.ScoresOn 3 [[34, 288, 291, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code269 [34, 288, 291, 291] (Eq.refl [34, 288, 291, 291]) (by decide) (by decide +kernel) checked269


private def code270 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 1, 4].get⟩
private def adj270 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 6, 7], [1, 4], [3, 5, 6, 10], [2, 4], [2, 4], [2, 8], [7, 9], [8, 10], [4, 9]]
private def witness270 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled270 : Vector Nat 11 := #v[0, 18, 17, 32, 53, 9, 9, 8, 6, 12, 20]
private theorem bfs270 : bfsCheck 11 (adjData adj270) (witnessData witness270) = true := Eq.refl true
private theorem scores270 : scoresCheck 11 2 (witnessData witness270) scaled270.toList = true := Eq.refl true
private theorem margin270 : marginCheck 11 (adjData adj270) scaled270.toList = true := Eq.refl true
private def vertices270 : Vector code270.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code270.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code270.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code270.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code270.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code270.extra 3))⟩]
private def edges270 : List (code270.Vertex × code270.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code270.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code270.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code270.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code270.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code270.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code270.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code270.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code270.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code270.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code270.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code270.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code270.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inl 2)]
private theorem increasing270 : MostafaCompact.increasing (vertices270.toList.map (vertexKey code270)) = true := Eq.refl true
private theorem verticesChecked270 : (letI := codeOrder code270; vertexVector code270.Vertex) = vertices270 :=
  vertexVector_of_increasing code270 vertices270 increasing270
private theorem edgesChecked270 : ((orderedEdges code270) == edges270) = true := Eq.refl true
private theorem adjRaw270 : ((predecessorsFrom code270 vertices270 edges270).toList == adj270.toList) = true := Eq.refl true
private theorem adjChecked270 : (letI := codeOrder code270; indexedPredecessors code270.graph) = adj270 := by
  rw [← predecessorsFrom_eq, verticesChecked270, beq_iff_eq.mp edgesChecked270]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw270)
private theorem checked270 :
    4 * codeD code270 < (Fintype.card code270.Vertex - 6) * codeC code270 :=
  MostafaFinal.strict_of_compact code270 adj270 witness270 scaled270 2
    adjChecked270.symm bfs270 scores270 margin270

private theorem key270 : MostafaFinal.ScoresOn 3 [[34, 289, 289, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code270 [34, 289, 289, 292] (Eq.refl [34, 289, 289, 292]) (by decide) (by decide +kernel) checked270


private def code271 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 2, 3].get⟩
private def adj271 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 6, 8], [1, 4], [3, 5, 7, 10], [2, 4], [2, 7], [4, 6], [2, 9], [8, 10], [4, 9]]
private def witness271 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled271 : Vector Nat 11 := #v[0, 18, 15, 32, 54, 13, 4, 10, 6, 7, 15]
private theorem bfs271 : bfsCheck 11 (adjData adj271) (witnessData witness271) = true := Eq.refl true
private theorem scores271 : scoresCheck 11 2 (witnessData witness271) scaled271.toList = true := Eq.refl true
private theorem margin271 : marginCheck 11 (adjData adj271) scaled271.toList = true := Eq.refl true
private def vertices271 : Vector code271.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code271.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code271.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code271.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code271.extra 3))⟩]
private def edges271 : List (code271.Vertex × code271.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code271.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code271.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code271.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code271.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code271.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code271.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code271.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code271.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code271.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code271.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code271.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inl 2)]
private theorem increasing271 : MostafaCompact.increasing (vertices271.toList.map (vertexKey code271)) = true := Eq.refl true
private theorem verticesChecked271 : (letI := codeOrder code271; vertexVector code271.Vertex) = vertices271 :=
  vertexVector_of_increasing code271 vertices271 increasing271
private theorem edgesChecked271 : ((orderedEdges code271) == edges271) = true := Eq.refl true
private theorem adjRaw271 : ((predecessorsFrom code271 vertices271 edges271).toList == adj271.toList) = true := Eq.refl true
private theorem adjChecked271 : (letI := codeOrder code271; indexedPredecessors code271.graph) = adj271 := by
  rw [← predecessorsFrom_eq, verticesChecked271, beq_iff_eq.mp edgesChecked271]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw271)
private theorem checked271 :
    4 * codeD code271 < (Fintype.card code271.Vertex - 6) * codeC code271 :=
  MostafaFinal.strict_of_compact code271 adj271 witness271 scaled271 2
    adjChecked271.symm bfs271 scores271 margin271

private theorem key271 : MostafaFinal.ScoresOn 3 [[34, 289, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code271 [34, 289, 290, 291] (Eq.refl [34, 289, 290, 291]) (by decide) (by decide +kernel) checked271


private def code272 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 2, 2, 2].get⟩
private def adj272 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 9], [1, 4], [3, 6, 8, 10], [2, 6], [4, 5], [2, 8], [4, 7], [2, 10], [4, 9]]
private def witness272 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 3), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (5, 3), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 3), (5, 3), (0, 1), (4, 3), (3, 3), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 3), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 3), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled272 : Vector Nat 11 := #v[0, 54, 36, 96, 162, 20, 38, 20, 38, 20, 38]
private theorem bfs272 : bfsCheck 11 (adjData adj272) (witnessData witness272) = true := Eq.refl true
private theorem scores272 : scoresCheck 11 6 (witnessData witness272) scaled272.toList = true := Eq.refl true
private theorem margin272 : marginCheck 11 (adjData adj272) scaled272.toList = true := Eq.refl true
private def vertices272 : Vector code272.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code272.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code272.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code272.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code272.extra 3))⟩]
private def edges272 : List (code272.Vertex × code272.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code272.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code272.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code272.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code272.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code272.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code272.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code272.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code272.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code272.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code272.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code272.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code272.extra 3))⟩, Sum.inl 2)]
private theorem increasing272 : MostafaCompact.increasing (vertices272.toList.map (vertexKey code272)) = true := Eq.refl true
private theorem verticesChecked272 : (letI := codeOrder code272; vertexVector code272.Vertex) = vertices272 :=
  vertexVector_of_increasing code272 vertices272 increasing272
private theorem edgesChecked272 : ((orderedEdges code272) == edges272) = true := Eq.refl true
private theorem adjRaw272 : ((predecessorsFrom code272 vertices272 edges272).toList == adj272.toList) = true := Eq.refl true
private theorem adjChecked272 : (letI := codeOrder code272; indexedPredecessors code272.graph) = adj272 := by
  rw [← predecessorsFrom_eq, verticesChecked272, beq_iff_eq.mp edgesChecked272]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw272)
private theorem checked272 :
    4 * codeD code272 < (Fintype.card code272.Vertex - 6) * codeC code272 :=
  MostafaFinal.strict_of_compact code272 adj272 witness272 scaled272 6
    adjChecked272.symm bfs272 scores272 margin272

private theorem key272 : MostafaFinal.ScoresOn 3 [[34, 290, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code272 [34, 290, 290, 290] (Eq.refl [34, 290, 290, 290]) (by decide) (by decide +kernel) checked272


private def code273 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 1, 4].get⟩
private def adj273 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 5], [2, 5, 6, 10], [3, 4], [2, 4], [2, 8], [7, 9], [8, 10], [4, 9]]
private def witness273 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (2, 1), (5, 2), (3, 2), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled273 : Vector Nat 11 := #v[0, 18, 20, 32, 56, 42, 0, 10, 4, 8, 18]
private theorem bfs273 : bfsCheck 11 (adjData adj273) (witnessData witness273) = true := Eq.refl true
private theorem scores273 : scoresCheck 11 2 (witnessData witness273) scaled273.toList = true := Eq.refl true
private theorem margin273 : marginCheck 11 (adjData adj273) scaled273.toList = true := Eq.refl true
private def vertices273 : Vector code273.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code273.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code273.extra 3))⟩]
private def edges273 : List (code273.Vertex × code273.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code273.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code273.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code273.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code273.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code273.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code273.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code273.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code273.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code273.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inl 2)]
private theorem increasing273 : MostafaCompact.increasing (vertices273.toList.map (vertexKey code273)) = true := Eq.refl true
private theorem verticesChecked273 : (letI := codeOrder code273; vertexVector code273.Vertex) = vertices273 :=
  vertexVector_of_increasing code273 vertices273 increasing273
private theorem edgesChecked273 : ((orderedEdges code273) == edges273) = true := Eq.refl true
private theorem adjRaw273 : ((predecessorsFrom code273 vertices273 edges273).toList == adj273.toList) = true := Eq.refl true
private theorem adjChecked273 : (letI := codeOrder code273; indexedPredecessors code273.graph) = adj273 := by
  rw [← predecessorsFrom_eq, verticesChecked273, beq_iff_eq.mp edgesChecked273]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw273)
private theorem checked273 :
    4 * codeD code273 < (Fintype.card code273.Vertex - 6) * codeC code273 :=
  MostafaFinal.strict_of_compact code273 adj273 witness273 scaled273 2
    adjChecked273.symm bfs273 scores273 margin273

private theorem key273 : MostafaFinal.ScoresOn 3 [[35, 288, 289, 292]] :=
  MostafaFinal.scoresOn_singleton_of_serial code273 [35, 288, 289, 292] (Eq.refl [35, 288, 289, 292]) (by decide) (by decide +kernel) checked273


private def code274 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 2, 3].get⟩
private def adj274 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 5, 7, 10], [3, 4], [2, 7], [4, 6], [2, 9], [8, 10], [4, 9]]
private def witness274 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled274 : Vector Nat 11 := #v[0, 18, 22, 32, 58, 42, 2, 6, 4, 2, 12]
private theorem bfs274 : bfsCheck 11 (adjData adj274) (witnessData witness274) = true := Eq.refl true
private theorem scores274 : scoresCheck 11 2 (witnessData witness274) scaled274.toList = true := Eq.refl true
private theorem margin274 : marginCheck 11 (adjData adj274) scaled274.toList = true := Eq.refl true
private def vertices274 : Vector code274.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code274.extra 3))⟩]
private def edges274 : List (code274.Vertex × code274.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code274.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code274.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code274.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code274.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code274.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code274.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code274.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code274.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inl 2)]
private theorem increasing274 : MostafaCompact.increasing (vertices274.toList.map (vertexKey code274)) = true := Eq.refl true
private theorem verticesChecked274 : (letI := codeOrder code274; vertexVector code274.Vertex) = vertices274 :=
  vertexVector_of_increasing code274 vertices274 increasing274
private theorem edgesChecked274 : ((orderedEdges code274) == edges274) = true := Eq.refl true
private theorem adjRaw274 : ((predecessorsFrom code274 vertices274 edges274).toList == adj274.toList) = true := Eq.refl true
private theorem adjChecked274 : (letI := codeOrder code274; indexedPredecessors code274.graph) = adj274 := by
  rw [← predecessorsFrom_eq, verticesChecked274, beq_iff_eq.mp edgesChecked274]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw274)
private theorem checked274 :
    4 * codeD code274 < (Fintype.card code274.Vertex - 6) * codeC code274 :=
  MostafaFinal.strict_of_compact code274 adj274 witness274 scaled274 2
    adjChecked274.symm bfs274 scores274 margin274

private theorem key274 : MostafaFinal.ScoresOn 3 [[35, 288, 290, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code274 [35, 288, 290, 291] (Eq.refl [35, 288, 290, 291]) (by decide) (by decide +kernel) checked274


private def code275 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 1, 1, 3].get⟩
private def adj275 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 8], [1, 6], [5, 6, 7, 10], [2, 4], [3, 4], [2, 4], [2, 9], [8, 10], [4, 9]]
private def witness275 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (4, 1), (5, 1), (3, 1), (5, 1), (7, 3), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (6, 3), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 3), (6, 3), (1, 1), (5, 3), (3, 3), (2, 1), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled275 : Vector Nat 11 := #v[0, 54, 41, 96, 169, 27, 126, 27, 14, 18, 46]
private theorem bfs275 : bfsCheck 11 (adjData adj275) (witnessData witness275) = true := Eq.refl true
private theorem scores275 : scoresCheck 11 6 (witnessData witness275) scaled275.toList = true := Eq.refl true
private theorem margin275 : marginCheck 11 (adjData adj275) scaled275.toList = true := Eq.refl true
private def vertices275 : Vector code275.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code275.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code275.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code275.extra 3))⟩]
private def edges275 : List (code275.Vertex × code275.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code275.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code275.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code275.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code275.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code275.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code275.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code275.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code275.extra 3))⟩, Sum.inl 2)]
private theorem increasing275 : MostafaCompact.increasing (vertices275.toList.map (vertexKey code275)) = true := Eq.refl true
private theorem verticesChecked275 : (letI := codeOrder code275; vertexVector code275.Vertex) = vertices275 :=
  vertexVector_of_increasing code275 vertices275 increasing275
private theorem edgesChecked275 : ((orderedEdges code275) == edges275) = true := Eq.refl true
private theorem adjRaw275 : ((predecessorsFrom code275 vertices275 edges275).toList == adj275.toList) = true := Eq.refl true
private theorem adjChecked275 : (letI := codeOrder code275; indexedPredecessors code275.graph) = adj275 := by
  rw [← predecessorsFrom_eq, verticesChecked275, beq_iff_eq.mp edgesChecked275]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw275)
private theorem checked275 :
    4 * codeD code275 < (Fintype.card code275.Vertex - 6) * codeC code275 :=
  MostafaFinal.strict_of_compact code275 adj275 witness275 scaled275 6
    adjChecked275.symm bfs275 scores275 margin275

private theorem key275 : MostafaFinal.ScoresOn 3 [[35, 289, 289, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code275 [35, 289, 289, 291] (Eq.refl [35, 289, 289, 291]) (by decide) (by decide +kernel) checked275


private def code276 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 1, 2, 2].get⟩
private def adj276 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 6, 8, 10], [2, 4], [3, 4], [2, 8], [4, 7], [2, 10], [4, 9]]
private def witness276 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled276 : Vector Nat 11 := #v[0, 18, 8, 32, 56, 10, 42, 3, 11, 3, 11]
private theorem bfs276 : bfsCheck 11 (adjData adj276) (witnessData witness276) = true := Eq.refl true
private theorem scores276 : scoresCheck 11 2 (witnessData witness276) scaled276.toList = true := Eq.refl true
private theorem margin276 : marginCheck 11 (adjData adj276) scaled276.toList = true := Eq.refl true
private def vertices276 : Vector code276.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code276.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code276.extra 3))⟩]
private def edges276 : List (code276.Vertex × code276.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code276.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code276.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code276.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code276.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code276.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code276.extra 3))⟩, Sum.inl 2)]
private theorem increasing276 : MostafaCompact.increasing (vertices276.toList.map (vertexKey code276)) = true := Eq.refl true
private theorem verticesChecked276 : (letI := codeOrder code276; vertexVector code276.Vertex) = vertices276 :=
  vertexVector_of_increasing code276 vertices276 increasing276
private theorem edgesChecked276 : ((orderedEdges code276) == edges276) = true := Eq.refl true
private theorem adjRaw276 : ((predecessorsFrom code276 vertices276 edges276).toList == adj276.toList) = true := Eq.refl true
private theorem adjChecked276 : (letI := codeOrder code276; indexedPredecessors code276.graph) = adj276 := by
  rw [← predecessorsFrom_eq, verticesChecked276, beq_iff_eq.mp edgesChecked276]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw276)
private theorem checked276 :
    4 * codeD code276 < (Fintype.card code276.Vertex - 6) * codeC code276 :=
  MostafaFinal.strict_of_compact code276 adj276 witness276 scaled276 2
    adjChecked276.symm bfs276 scores276 margin276

private theorem key276 : MostafaFinal.ScoresOn 3 [[35, 289, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code276 [35, 289, 290, 290] (Eq.refl [35, 289, 290, 290]) (by decide) (by decide +kernel) checked276


private def code277 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 0, 1, 3].get⟩
private def adj277 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 6, 7, 10], [3, 7], [2, 4], [4, 5], [2, 9], [8, 10], [4, 9]]
private def witness277 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled277 : Vector Nat 11 := #v[0, 18, 15, 32, 55, 42, 0, 48, 3, 2, 13]
private theorem bfs277 : bfsCheck 11 (adjData adj277) (witnessData witness277) = true := Eq.refl true
private theorem scores277 : scoresCheck 11 2 (witnessData witness277) scaled277.toList = true := Eq.refl true
private theorem margin277 : marginCheck 11 (adjData adj277) scaled277.toList = true := Eq.refl true
private def vertices277 : Vector code277.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code277.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code277.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code277.extra 3))⟩]
private def edges277 : List (code277.Vertex × code277.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code277.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code277.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code277.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code277.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code277.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code277.extra 3))⟩, Sum.inl 2)]
private theorem increasing277 : MostafaCompact.increasing (vertices277.toList.map (vertexKey code277)) = true := Eq.refl true
private theorem verticesChecked277 : (letI := codeOrder code277; vertexVector code277.Vertex) = vertices277 :=
  vertexVector_of_increasing code277 vertices277 increasing277
private theorem edgesChecked277 : ((orderedEdges code277) == edges277) = true := Eq.refl true
private theorem adjRaw277 : ((predecessorsFrom code277 vertices277 edges277).toList == adj277.toList) = true := Eq.refl true
private theorem adjChecked277 : (letI := codeOrder code277; indexedPredecessors code277.graph) = adj277 := by
  rw [← predecessorsFrom_eq, verticesChecked277, beq_iff_eq.mp edgesChecked277]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw277)
private theorem checked277 :
    4 * codeD code277 < (Fintype.card code277.Vertex - 6) * codeC code277 :=
  MostafaFinal.strict_of_compact code277 adj277 witness277 scaled277 2
    adjChecked277.symm bfs277 scores277 margin277

private theorem key277 : MostafaFinal.ScoresOn 3 [[36, 288, 289, 291]] :=
  MostafaFinal.scoresOn_singleton_of_serial code277 [36, 288, 289, 291] (Eq.refl [36, 288, 289, 291]) (by decide) (by decide +kernel) checked277


private def code278 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 0, 2, 2].get⟩
private def adj278 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 9], [1, 5], [2, 7, 8, 10], [3, 8], [2, 7], [4, 6], [4, 5], [2, 10], [4, 9]]
private def witness278 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (2, 1), (3, 3)], #v[(6, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 3), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (2, 2), (4, 2), (2, 1), (3, 3), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (3, 3), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled278 : Vector Nat 11 := #v[0, 54, 50, 96, 170, 126, 5, 20, 144, 5, 20]
private theorem bfs278 : bfsCheck 11 (adjData adj278) (witnessData witness278) = true := Eq.refl true
private theorem scores278 : scoresCheck 11 6 (witnessData witness278) scaled278.toList = true := Eq.refl true
private theorem margin278 : marginCheck 11 (adjData adj278) scaled278.toList = true := Eq.refl true
private def vertices278 : Vector code278.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code278.extra 3))⟩]
private def edges278 : List (code278.Vertex × code278.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code278.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code278.extra 3))⟩, Sum.inl 2)]
private theorem increasing278 : MostafaCompact.increasing (vertices278.toList.map (vertexKey code278)) = true := Eq.refl true
private theorem verticesChecked278 : (letI := codeOrder code278; vertexVector code278.Vertex) = vertices278 :=
  vertexVector_of_increasing code278 vertices278 increasing278
private theorem edgesChecked278 : ((orderedEdges code278) == edges278) = true := Eq.refl true
private theorem adjRaw278 : ((predecessorsFrom code278 vertices278 edges278).toList == adj278.toList) = true := Eq.refl true
private theorem adjChecked278 : (letI := codeOrder code278; indexedPredecessors code278.graph) = adj278 := by
  rw [← predecessorsFrom_eq, verticesChecked278, beq_iff_eq.mp edgesChecked278]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw278)
private theorem checked278 :
    4 * codeD code278 < (Fintype.card code278.Vertex - 6) * codeC code278 :=
  MostafaFinal.strict_of_compact code278 adj278 witness278 scaled278 6
    adjChecked278.symm bfs278 scores278 margin278

private theorem key278 : MostafaFinal.ScoresOn 3 [[36, 288, 290, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code278 [36, 288, 290, 290] (Eq.refl [36, 288, 290, 290]) (by decide) (by decide +kernel) checked278


private def code279 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 1, 1, 2].get⟩
private def adj279 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 8, 10], [2, 4], [3, 8], [2, 4], [4, 6], [2, 10], [4, 9]]
private def witness279 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (0, 1), (5, 2), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled279 : Vector Nat 11 := #v[0, 18, 5, 32, 55, 6, 42, 6, 48, 2, 12]
private theorem bfs279 : bfsCheck 11 (adjData adj279) (witnessData witness279) = true := Eq.refl true
private theorem scores279 : scoresCheck 11 2 (witnessData witness279) scaled279.toList = true := Eq.refl true
private theorem margin279 : marginCheck 11 (adjData adj279) scaled279.toList = true := Eq.refl true
private def vertices279 : Vector code279.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code279.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩]
private def edges279 : List (code279.Vertex × code279.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code279.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code279.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inl 2)]
private theorem increasing279 : MostafaCompact.increasing (vertices279.toList.map (vertexKey code279)) = true := Eq.refl true
private theorem verticesChecked279 : (letI := codeOrder code279; vertexVector code279.Vertex) = vertices279 :=
  vertexVector_of_increasing code279 vertices279 increasing279
private theorem edgesChecked279 : ((orderedEdges code279) == edges279) = true := Eq.refl true
private theorem adjRaw279 : ((predecessorsFrom code279 vertices279 edges279).toList == adj279.toList) = true := Eq.refl true
private theorem adjChecked279 : (letI := codeOrder code279; indexedPredecessors code279.graph) = adj279 := by
  rw [← predecessorsFrom_eq, verticesChecked279, beq_iff_eq.mp edgesChecked279]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw279)
private theorem checked279 :
    4 * codeD code279 < (Fintype.card code279.Vertex - 6) * codeC code279 :=
  MostafaFinal.strict_of_compact code279 adj279 witness279 scaled279 2
    adjChecked279.symm bfs279 scores279 margin279

private theorem key279 : MostafaFinal.ScoresOn 3 [[36, 289, 289, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code279 [36, 289, 289, 290] (Eq.refl [36, 289, 289, 290]) (by decide) (by decide +kernel) checked279


private def code280 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[5, 0, 1, 2].get⟩
private def adj280 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 6, 9, 10], [3, 7], [2, 4], [5, 10], [2, 9], [4, 8], [4, 7]]
private def witness280 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (8, 2), (7, 1), (5, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (7, 2), (6, 1), (4, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (6, 2), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(8, 2), (7, 2), (1, 1), (6, 2), (2, 2), (5, 2), (2, 1), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(7, 1), (6, 1), (2, 2), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled280 : Vector Nat 11 := #v[0, 18, 9, 32, 51, 42, 0, 48, 1, 7, 50]
private theorem bfs280 : bfsCheck 11 (adjData adj280) (witnessData witness280) = true := Eq.refl true
private theorem scores280 : scoresCheck 11 2 (witnessData witness280) scaled280.toList = true := Eq.refl true
private theorem margin280 : marginCheck 11 (adjData adj280) scaled280.toList = true := Eq.refl true
private def vertices280 : Vector code280.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code280.extra 0))⟩]
private def edges280 : List (code280.Vertex × code280.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inl 2)]
private theorem increasing280 : MostafaCompact.increasing (vertices280.toList.map (vertexKey code280)) = true := Eq.refl true
private theorem verticesChecked280 : (letI := codeOrder code280; vertexVector code280.Vertex) = vertices280 :=
  vertexVector_of_increasing code280 vertices280 increasing280
private theorem edgesChecked280 : ((orderedEdges code280) == edges280) = true := Eq.refl true
private theorem adjRaw280 : ((predecessorsFrom code280 vertices280 edges280).toList == adj280.toList) = true := Eq.refl true
private theorem adjChecked280 : (letI := codeOrder code280; indexedPredecessors code280.graph) = adj280 := by
  rw [← predecessorsFrom_eq, verticesChecked280, beq_iff_eq.mp edgesChecked280]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw280)
private theorem checked280 :
    4 * codeD code280 < (Fintype.card code280.Vertex - 6) * codeC code280 :=
  MostafaFinal.strict_of_compact code280 adj280 witness280 scaled280 2
    adjChecked280.symm bfs280 scores280 margin280

private theorem key280 : MostafaFinal.ScoresOn 3 [[37, 288, 289, 290]] :=
  MostafaFinal.scoresOn_singleton_of_serial code280 [37, 288, 289, 290] (Eq.refl [37, 288, 289, 290]) (by decide) (by decide +kernel) checked280


private def code281 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[5, 1, 1, 1].get⟩
private def adj281 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 9, 10], [2, 4], [3, 8], [2, 4], [6, 10], [2, 4], [4, 8]]
private def witness281 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (8, 3), (2, 1), (6, 1), (7, 1), (3, 1), (7, 1), (4, 1), (7, 1), (5, 1)], #v[(1, 1), (0, 1), (7, 3), (1, 1), (5, 1), (6, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1)], #v[(8, 3), (7, 3), (0, 1), (6, 3), (2, 3), (1, 1), (5, 3), (1, 1), (4, 3), (1, 1), (3, 3)], #v[(2, 1), (1, 1), (6, 3), (0, 1), (4, 1), (5, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 3), (4, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 2), (2, 1)], #v[(3, 1), (2, 1), (5, 3), (1, 1), (3, 1), (4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]
private def scaled281 : Vector Nat 11 := #v[0, 54, 9, 96, 153, 14, 126, 14, 144, 14, 150]
private theorem bfs281 : bfsCheck 11 (adjData adj281) (witnessData witness281) = true := Eq.refl true
private theorem scores281 : scoresCheck 11 6 (witnessData witness281) scaled281.toList = true := Eq.refl true
private theorem margin281 : marginCheck 11 (adjData adj281) scaled281.toList = true := Eq.refl true
private def vertices281 : Vector code281.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code281.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code281.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code281.extra 0))⟩]
private def edges281 : List (code281.Vertex × code281.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code281.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code281.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code281.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code281.extra 3))⟩, Sum.inl 2)]
private theorem increasing281 : MostafaCompact.increasing (vertices281.toList.map (vertexKey code281)) = true := Eq.refl true
private theorem verticesChecked281 : (letI := codeOrder code281; vertexVector code281.Vertex) = vertices281 :=
  vertexVector_of_increasing code281 vertices281 increasing281
private theorem edgesChecked281 : ((orderedEdges code281) == edges281) = true := Eq.refl true
private theorem adjRaw281 : ((predecessorsFrom code281 vertices281 edges281).toList == adj281.toList) = true := Eq.refl true
private theorem adjChecked281 : (letI := codeOrder code281; indexedPredecessors code281.graph) = adj281 := by
  rw [← predecessorsFrom_eq, verticesChecked281, beq_iff_eq.mp edgesChecked281]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw281)
private theorem checked281 :
    4 * codeD code281 < (Fintype.card code281.Vertex - 6) * codeC code281 :=
  MostafaFinal.strict_of_compact code281 adj281 witness281 scaled281 6
    adjChecked281.symm bfs281 scores281 margin281

private theorem key281 : MostafaFinal.ScoresOn 3 [[37, 289, 289, 289]] :=
  MostafaFinal.scoresOn_singleton_of_serial code281 [37, 289, 289, 289] (Eq.refl [37, 289, 289, 289]) (by decide) (by decide +kernel) checked281

def keys : List (List ℕ) := [[33, 290, 290, 291],
  [34, 288, 289, 293],
  [34, 288, 290, 292],
  [34, 288, 291, 291],
  [34, 289, 289, 292],
  [34, 289, 290, 291],
  [34, 290, 290, 290],
  [35, 288, 289, 292],
  [35, 288, 290, 291],
  [35, 289, 289, 291],
  [35, 289, 290, 290],
  [36, 288, 289, 291],
  [36, 288, 290, 290],
  [36, 289, 289, 290],
  [37, 288, 289, 290],
  [37, 289, 289, 289]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key266, MostafaFinal.scoresOn_append.mpr
        ⟨key267, MostafaFinal.scoresOn_append.mpr
          ⟨key268, MostafaFinal.scoresOn_append.mpr
            ⟨key269, MostafaFinal.scoresOn_append.mpr
              ⟨key270, MostafaFinal.scoresOn_append.mpr
                ⟨key271, MostafaFinal.scoresOn_append.mpr
                  ⟨key272, MostafaFinal.scoresOn_append.mpr
                    ⟨key273, MostafaFinal.scoresOn_append.mpr
                      ⟨key274, MostafaFinal.scoresOn_append.mpr
                        ⟨key275, MostafaFinal.scoresOn_append.mpr
                          ⟨key276, MostafaFinal.scoresOn_append.mpr
                            ⟨key277, MostafaFinal.scoresOn_append.mpr
                              ⟨key278, MostafaFinal.scoresOn_append.mpr
                                ⟨key279, MostafaFinal.scoresOn_append.mpr
                                  ⟨key280, key281⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At266N16
