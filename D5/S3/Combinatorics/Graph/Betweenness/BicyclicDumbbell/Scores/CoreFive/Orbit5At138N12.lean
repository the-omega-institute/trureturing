/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At138N12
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
namespace Orbit5At138N12

private def code138 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 2, 0, 2, 0, 1].get⟩
private def adj138 : Vector (List (Fin 10)) 10 := #v[[6], [3], [4, 6, 7], [1, 5], [2, 8, 9], [3, 6], [0, 2, 5, 9], [2, 8], [4, 7], [4, 6]]
private def witness138 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 3), (2, 1)], #v[(4, 1), (0, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (5, 1), (6, 3), (4, 1)], #v[(2, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(3, 1), (1, 1), (3, 1), (0, 1), (4, 2), (1, 1), (2, 1), (4, 1), (5, 3), (3, 1)], #v[(3, 2), (5, 2), (1, 1), (4, 2), (0, 1), (3, 2), (2, 2), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 3), (2, 1)], #v[(1, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 3), (1, 1)], #v[(3, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 3)], #v[(4, 3), (6, 3), (2, 2), (5, 3), (1, 1), (4, 3), (3, 3), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (3, 3), (2, 1), (0, 1)]]
private def scaled138 : Vector Nat 10 := #v[0, 0, 72, 48, 36, 84, 143, 13, 5, 25]
private theorem bfs138 : bfsCheck 10 (adjData adj138) (witnessData witness138) = true := Eq.refl true
private theorem scores138 : scoresCheck 10 6 (witnessData witness138) scaled138.toList = true := Eq.refl true
private theorem margin138 : marginCheck 10 (adjData adj138) scaled138.toList = true := Eq.refl true
private def vertices138 : Vector code138.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code138.extra 5))⟩]
private def edges138 : List (code138.Vertex × code138.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code138.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code138.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code138.extra 5))⟩, Sum.inl 4)]
private theorem increasing138 : MostafaCompact.increasing (vertices138.toList.map (vertexKey code138)) = true := Eq.refl true
private theorem verticesChecked138 : (letI := codeOrder code138; vertexVector code138.Vertex) = vertices138 :=
  vertexVector_of_increasing code138 vertices138 increasing138
private theorem edgesChecked138 : ((orderedEdges code138) == edges138) = true := Eq.refl true
private theorem adjRaw138 : ((predecessorsFrom code138 vertices138 edges138).toList == adj138.toList) = true := Eq.refl true
private theorem adjChecked138 : (letI := codeOrder code138; indexedPredecessors code138.graph) = adj138 := by
  rw [← predecessorsFrom_eq, verticesChecked138, beq_iff_eq.mp edgesChecked138]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw138)
private theorem checked138 :
    4 * codeD code138 < (Fintype.card code138.Vertex - 6) * codeC code138 :=
  MostafaFinal.strict_of_compact code138 adj138 witness138 scaled138 6
    adjChecked138.symm bfs138 scores138 margin138

private theorem key138 : MostafaFinal.ScoresOn 5 [[64, 322, 560, 562, 576, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code138 [64, 322, 560, 562, 576, 833] (Eq.refl [64, 322, 560, 562, 576, 833]) (by decide) (by decide +kernel) checked138


private def code139 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 2, 0, 3, 0, 0].get⟩
private def adj139 : Vector (List (Fin 10)) 10 := #v[[6], [3], [4, 6, 7], [1, 5], [2, 6, 9], [3, 6], [0, 2, 4, 5], [2, 8], [7, 9], [4, 8]]
private def witness139 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (6, 2), (2, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled139 : Vector Nat 10 := #v[0, 0, 17, 16, 17, 28, 46, 7, 2, 7]
private theorem bfs139 : bfsCheck 10 (adjData adj139) (witnessData witness139) = true := Eq.refl true
private theorem scores139 : scoresCheck 10 2 (witnessData witness139) scaled139.toList = true := Eq.refl true
private theorem margin139 : marginCheck 10 (adjData adj139) scaled139.toList = true := Eq.refl true
private def vertices139 : Vector code139.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code139.extra 3))⟩]
private def edges139 : List (code139.Vertex × code139.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code139.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code139.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code139.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing139 : MostafaCompact.increasing (vertices139.toList.map (vertexKey code139)) = true := Eq.refl true
private theorem verticesChecked139 : (letI := codeOrder code139; vertexVector code139.Vertex) = vertices139 :=
  vertexVector_of_increasing code139 vertices139 increasing139
private theorem edgesChecked139 : ((orderedEdges code139) == edges139) = true := Eq.refl true
private theorem adjRaw139 : ((predecessorsFrom code139 vertices139 edges139).toList == adj139.toList) = true := Eq.refl true
private theorem adjChecked139 : (letI := codeOrder code139; indexedPredecessors code139.graph) = adj139 := by
  rw [← predecessorsFrom_eq, verticesChecked139, beq_iff_eq.mp edgesChecked139]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw139)
private theorem checked139 :
    4 * codeD code139 < (Fintype.card code139.Vertex - 6) * codeC code139 :=
  MostafaFinal.strict_of_compact code139 adj139 witness139 scaled139 2
    adjChecked139.symm bfs139 scores139 margin139

private theorem key139 : MostafaFinal.ScoresOn 5 [[64, 322, 560, 563, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code139 [64, 322, 560, 563, 576, 832] (Eq.refl [64, 322, 560, 563, 576, 832]) (by decide) (by decide +kernel) checked139


private def code140 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 2, 1, 1, 0, 1].get⟩
private def adj140 : Vector (List (Fin 10)) 10 := #v[[6], [3], [6, 7, 8], [1, 5], [7, 8, 9], [3, 6], [0, 2, 5, 9], [2, 4], [2, 4], [4, 6]]
private def witness140 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2), (2, 1)], #v[(3, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1), (2, 1)], #v[(2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]
private def scaled140 : Vector Nat 10 := #v[0, 0, 21, 16, 5, 28, 48, 1, 1, 10]
private theorem bfs140 : bfsCheck 10 (adjData adj140) (witnessData witness140) = true := Eq.refl true
private theorem scores140 : scoresCheck 10 2 (witnessData witness140) scaled140.toList = true := Eq.refl true
private theorem margin140 : marginCheck 10 (adjData adj140) scaled140.toList = true := Eq.refl true
private def vertices140 : Vector code140.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code140.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code140.extra 5))⟩]
private def edges140 : List (code140.Vertex × code140.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code140.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code140.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code140.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code140.extra 5))⟩, Sum.inl 4)]
private theorem increasing140 : MostafaCompact.increasing (vertices140.toList.map (vertexKey code140)) = true := Eq.refl true
private theorem verticesChecked140 : (letI := codeOrder code140; vertexVector code140.Vertex) = vertices140 :=
  vertexVector_of_increasing code140 vertices140 increasing140
private theorem edgesChecked140 : ((orderedEdges code140) == edges140) = true := Eq.refl true
private theorem adjRaw140 : ((predecessorsFrom code140 vertices140 edges140).toList == adj140.toList) = true := Eq.refl true
private theorem adjChecked140 : (letI := codeOrder code140; indexedPredecessors code140.graph) = adj140 := by
  rw [← predecessorsFrom_eq, verticesChecked140, beq_iff_eq.mp edgesChecked140]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw140)
private theorem checked140 :
    4 * codeD code140 < (Fintype.card code140.Vertex - 6) * codeC code140 :=
  MostafaFinal.strict_of_compact code140 adj140 witness140 scaled140 2
    adjChecked140.symm bfs140 scores140 margin140

private theorem key140 : MostafaFinal.ScoresOn 5 [[64, 322, 561, 561, 576, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code140 [64, 322, 561, 561, 576, 833] (Eq.refl [64, 322, 561, 561, 576, 833]) (by decide) (by decide +kernel) checked140


private def code141 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 2, 1, 2, 0, 0].get⟩
private def adj141 : Vector (List (Fin 10)) 10 := #v[[6], [3], [6, 7, 8], [1, 5], [6, 7, 9], [3, 6], [0, 2, 4, 5], [2, 4], [2, 9], [4, 8]]
private def witness141 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(2, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(2, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled141 : Vector Nat 10 := #v[0, 0, 17, 16, 17, 28, 47, 1, 2, 2]
private theorem bfs141 : bfsCheck 10 (adjData adj141) (witnessData witness141) = true := Eq.refl true
private theorem scores141 : scoresCheck 10 2 (witnessData witness141) scaled141.toList = true := Eq.refl true
private theorem margin141 : marginCheck 10 (adjData adj141) scaled141.toList = true := Eq.refl true
private def vertices141 : Vector code141.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code141.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code141.extra 1))⟩, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code141.extra 3))⟩]
private def edges141 : List (code141.Vertex × code141.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code141.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code141.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code141.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code141.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code141.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code141.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing141 : MostafaCompact.increasing (vertices141.toList.map (vertexKey code141)) = true := Eq.refl true
private theorem verticesChecked141 : (letI := codeOrder code141; vertexVector code141.Vertex) = vertices141 :=
  vertexVector_of_increasing code141 vertices141 increasing141
private theorem edgesChecked141 : ((orderedEdges code141) == edges141) = true := Eq.refl true
private theorem adjRaw141 : ((predecessorsFrom code141 vertices141 edges141).toList == adj141.toList) = true := Eq.refl true
private theorem adjChecked141 : (letI := codeOrder code141; indexedPredecessors code141.graph) = adj141 := by
  rw [← predecessorsFrom_eq, verticesChecked141, beq_iff_eq.mp edgesChecked141]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw141)
private theorem checked141 :
    4 * codeD code141 < (Fintype.card code141.Vertex - 6) * codeC code141 :=
  MostafaFinal.strict_of_compact code141 adj141 witness141 scaled141 2
    adjChecked141.symm bfs141 scores141 margin141

private theorem key141 : MostafaFinal.ScoresOn 5 [[64, 322, 561, 562, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code141 [64, 322, 561, 562, 576, 832] (Eq.refl [64, 322, 561, 562, 576, 832]) (by decide) (by decide +kernel) checked141


private def code142 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 3, 0, 2, 0, 0].get⟩
private def adj142 : Vector (List (Fin 10)) 10 := #v[[6], [3], [4, 6, 8], [1, 5], [2, 6, 9], [3, 7], [0, 2, 4, 7], [5, 6], [2, 9], [4, 8]]
private def witness142 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 1), (6, 1)], #v[(2, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (5, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (4, 1)], #v[(1, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(3, 1), (6, 1), (1, 1), (5, 1), (2, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (6, 1), (2, 2), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1)]]
private def scaled142 : Vector Nat 10 := #v[0, 0, 13, 16, 13, 28, 48, 36, 1, 1]
private theorem bfs142 : bfsCheck 10 (adjData adj142) (witnessData witness142) = true := Eq.refl true
private theorem scores142 : scoresCheck 10 2 (witnessData witness142) scaled142.toList = true := Eq.refl true
private theorem margin142 : marginCheck 10 (adjData adj142) scaled142.toList = true := Eq.refl true
private def vertices142 : Vector code142.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inl 4, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code142.extra 3))⟩]
private def edges142 : List (code142.Vertex × code142.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code142.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code142.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code142.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code142.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing142 : MostafaCompact.increasing (vertices142.toList.map (vertexKey code142)) = true := Eq.refl true
private theorem verticesChecked142 : (letI := codeOrder code142; vertexVector code142.Vertex) = vertices142 :=
  vertexVector_of_increasing code142 vertices142 increasing142
private theorem edgesChecked142 : ((orderedEdges code142) == edges142) = true := Eq.refl true
private theorem adjRaw142 : ((predecessorsFrom code142 vertices142 edges142).toList == adj142.toList) = true := Eq.refl true
private theorem adjChecked142 : (letI := codeOrder code142; indexedPredecessors code142.graph) = adj142 := by
  rw [← predecessorsFrom_eq, verticesChecked142, beq_iff_eq.mp edgesChecked142]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw142)
private theorem checked142 :
    4 * codeD code142 < (Fintype.card code142.Vertex - 6) * codeC code142 :=
  MostafaFinal.strict_of_compact code142 adj142 witness142 scaled142 2
    adjChecked142.symm bfs142 scores142 margin142

private theorem key142 : MostafaFinal.ScoresOn 5 [[64, 323, 560, 562, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code142 [64, 323, 560, 562, 576, 832] (Eq.refl [64, 323, 560, 562, 576, 832]) (by decide) (by decide +kernel) checked142


private def code143 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 3, 1, 1, 0, 0].get⟩
private def adj143 : Vector (List (Fin 10)) 10 := #v[[6], [3], [6, 8, 9], [1, 5], [6, 8, 9], [3, 7], [0, 2, 4, 7], [5, 6], [2, 4], [2, 4]]
private def witness143 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (3, 2)], #v[(5, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 2), (6, 2)], #v[(2, 1), (5, 1), (0, 1), (4, 1), (2, 3), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (5, 2)], #v[(2, 1), (5, 1), (2, 3), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (4, 2)], #v[(1, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (2, 2)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (3, 2)], #v[(3, 2), (6, 2), (1, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (2, 2)], #v[(3, 2), (6, 2), (1, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (2, 2), (0, 1)]]
private def scaled143 : Vector Nat 10 := #v[0, 0, 39, 48, 39, 84, 146, 108, 2, 2]
private theorem bfs143 : bfsCheck 10 (adjData adj143) (witnessData witness143) = true := Eq.refl true
private theorem scores143 : scoresCheck 10 6 (witnessData witness143) scaled143.toList = true := Eq.refl true
private theorem margin143 : marginCheck 10 (adjData adj143) scaled143.toList = true := Eq.refl true
private def vertices143 : Vector code143.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inl 4, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩]
private def edges143 : List (code143.Vertex × code143.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code143.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code143.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code143.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing143 : MostafaCompact.increasing (vertices143.toList.map (vertexKey code143)) = true := Eq.refl true
private theorem verticesChecked143 : (letI := codeOrder code143; vertexVector code143.Vertex) = vertices143 :=
  vertexVector_of_increasing code143 vertices143 increasing143
private theorem edgesChecked143 : ((orderedEdges code143) == edges143) = true := Eq.refl true
private theorem adjRaw143 : ((predecessorsFrom code143 vertices143 edges143).toList == adj143.toList) = true := Eq.refl true
private theorem adjChecked143 : (letI := codeOrder code143; indexedPredecessors code143.graph) = adj143 := by
  rw [← predecessorsFrom_eq, verticesChecked143, beq_iff_eq.mp edgesChecked143]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw143)
private theorem checked143 :
    4 * codeD code143 < (Fintype.card code143.Vertex - 6) * codeC code143 :=
  MostafaFinal.strict_of_compact code143 adj143 witness143 scaled143 6
    adjChecked143.symm bfs143 scores143 margin143

private theorem key143 : MostafaFinal.ScoresOn 5 [[64, 323, 561, 561, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code143 [64, 323, 561, 561, 576, 832] (Eq.refl [64, 323, 561, 561, 576, 832]) (by decide) (by decide +kernel) checked143


private def code144 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 1, 0, 2, 0, 1].get⟩
private def adj144 : Vector (List (Fin 10)) 10 := #v[[1], [0, 6], [4], [5, 6, 7], [2, 6], [3, 8, 9], [1, 3, 4, 9], [3, 8], [5, 7], [5, 6]]
private def witness144 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (4, 1), (5, 3), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 3), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (4, 1), (5, 3), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (3, 1), (4, 3), (2, 1)], #v[(4, 2), (3, 2), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 3), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 3)], #v[(5, 3), (4, 3), (5, 3), (2, 2), (4, 3), (1, 1), (3, 3), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (3, 3), (2, 1), (0, 1)]]
private def scaled144 : Vector Nat 10 := #v[0, 48, 0, 72, 48, 36, 149, 13, 5, 25]
private theorem bfs144 : bfsCheck 10 (adjData adj144) (witnessData witness144) = true := Eq.refl true
private theorem scores144 : scoresCheck 10 6 (witnessData witness144) scaled144.toList = true := Eq.refl true
private theorem margin144 : marginCheck 10 (adjData adj144) scaled144.toList = true := Eq.refl true
private def vertices144 : Vector code144.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code144.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code144.extra 5))⟩]
private def edges144 : List (code144.Vertex × code144.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code144.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code144.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code144.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code144.extra 5))⟩, Sum.inl 4)]
private theorem increasing144 : MostafaCompact.increasing (vertices144.toList.map (vertexKey code144)) = true := Eq.refl true
private theorem verticesChecked144 : (letI := codeOrder code144; vertexVector code144.Vertex) = vertices144 :=
  vertexVector_of_increasing code144 vertices144 increasing144
private theorem edgesChecked144 : ((orderedEdges code144) == edges144) = true := Eq.refl true
private theorem adjRaw144 : ((predecessorsFrom code144 vertices144 edges144).toList == adj144.toList) = true := Eq.refl true
private theorem adjChecked144 : (letI := codeOrder code144; indexedPredecessors code144.graph) = adj144 := by
  rw [← predecessorsFrom_eq, verticesChecked144, beq_iff_eq.mp edgesChecked144]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw144)
private theorem checked144 :
    4 * codeD code144 < (Fintype.card code144.Vertex - 6) * codeC code144 :=
  MostafaFinal.strict_of_compact code144 adj144 witness144 scaled144 6
    adjChecked144.symm bfs144 scores144 margin144

private theorem key144 : MostafaFinal.ScoresOn 5 [[65, 321, 560, 562, 576, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code144 [65, 321, 560, 562, 576, 833] (Eq.refl [65, 321, 560, 562, 576, 833]) (by decide) (by decide +kernel) checked144


private def code145 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 1, 0, 3, 0, 0].get⟩
private def adj145 : Vector (List (Fin 10)) 10 := #v[[1], [0, 6], [4], [5, 6, 7], [2, 6], [3, 6, 9], [1, 3, 4, 5], [3, 8], [7, 9], [5, 8]]
private def witness145 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (5, 2), (2, 1), (4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled145 : Vector Nat 10 := #v[0, 16, 0, 17, 16, 17, 48, 7, 2, 7]
private theorem bfs145 : bfsCheck 10 (adjData adj145) (witnessData witness145) = true := Eq.refl true
private theorem scores145 : scoresCheck 10 2 (witnessData witness145) scaled145.toList = true := Eq.refl true
private theorem margin145 : marginCheck 10 (adjData adj145) scaled145.toList = true := Eq.refl true
private def vertices145 : Vector code145.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code145.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code145.extra 3))⟩]
private def edges145 : List (code145.Vertex × code145.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code145.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code145.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code145.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code145.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code145.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing145 : MostafaCompact.increasing (vertices145.toList.map (vertexKey code145)) = true := Eq.refl true
private theorem verticesChecked145 : (letI := codeOrder code145; vertexVector code145.Vertex) = vertices145 :=
  vertexVector_of_increasing code145 vertices145 increasing145
private theorem edgesChecked145 : ((orderedEdges code145) == edges145) = true := Eq.refl true
private theorem adjRaw145 : ((predecessorsFrom code145 vertices145 edges145).toList == adj145.toList) = true := Eq.refl true
private theorem adjChecked145 : (letI := codeOrder code145; indexedPredecessors code145.graph) = adj145 := by
  rw [← predecessorsFrom_eq, verticesChecked145, beq_iff_eq.mp edgesChecked145]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw145)
private theorem checked145 :
    4 * codeD code145 < (Fintype.card code145.Vertex - 6) * codeC code145 :=
  MostafaFinal.strict_of_compact code145 adj145 witness145 scaled145 2
    adjChecked145.symm bfs145 scores145 margin145

private theorem key145 : MostafaFinal.ScoresOn 5 [[65, 321, 560, 563, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code145 [65, 321, 560, 563, 576, 832] (Eq.refl [65, 321, 560, 563, 576, 832]) (by decide) (by decide +kernel) checked145


private def code146 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 1, 1, 1, 0, 1].get⟩
private def adj146 : Vector (List (Fin 10)) 10 := #v[[1], [0, 6], [4], [6, 7, 8], [2, 6], [7, 8, 9], [1, 3, 4, 9], [3, 5], [3, 5], [5, 6]]
private def witness146 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]
private def scaled146 : Vector Nat 10 := #v[0, 16, 0, 21, 16, 5, 50, 1, 1, 10]
private theorem bfs146 : bfsCheck 10 (adjData adj146) (witnessData witness146) = true := Eq.refl true
private theorem scores146 : scoresCheck 10 2 (witnessData witness146) scaled146.toList = true := Eq.refl true
private theorem margin146 : marginCheck 10 (adjData adj146) scaled146.toList = true := Eq.refl true
private def vertices146 : Vector code146.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code146.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code146.extra 5))⟩]
private def edges146 : List (code146.Vertex × code146.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code146.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code146.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code146.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code146.extra 5))⟩, Sum.inl 4)]
private theorem increasing146 : MostafaCompact.increasing (vertices146.toList.map (vertexKey code146)) = true := Eq.refl true
private theorem verticesChecked146 : (letI := codeOrder code146; vertexVector code146.Vertex) = vertices146 :=
  vertexVector_of_increasing code146 vertices146 increasing146
private theorem edgesChecked146 : ((orderedEdges code146) == edges146) = true := Eq.refl true
private theorem adjRaw146 : ((predecessorsFrom code146 vertices146 edges146).toList == adj146.toList) = true := Eq.refl true
private theorem adjChecked146 : (letI := codeOrder code146; indexedPredecessors code146.graph) = adj146 := by
  rw [← predecessorsFrom_eq, verticesChecked146, beq_iff_eq.mp edgesChecked146]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw146)
private theorem checked146 :
    4 * codeD code146 < (Fintype.card code146.Vertex - 6) * codeC code146 :=
  MostafaFinal.strict_of_compact code146 adj146 witness146 scaled146 2
    adjChecked146.symm bfs146 scores146 margin146

private theorem key146 : MostafaFinal.ScoresOn 5 [[65, 321, 561, 561, 576, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code146 [65, 321, 561, 561, 576, 833] (Eq.refl [65, 321, 561, 561, 576, 833]) (by decide) (by decide +kernel) checked146


private def code147 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 1, 1, 2, 0, 0].get⟩
private def adj147 : Vector (List (Fin 10)) 10 := #v[[1], [0, 6], [4], [6, 7, 8], [2, 6], [6, 7, 9], [1, 3, 4, 5], [3, 5], [3, 9], [5, 8]]
private def witness147 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 2), (3, 2), (4, 2), (1, 1), (3, 2), (1, 1), (2, 2), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled147 : Vector Nat 10 := #v[0, 16, 0, 17, 16, 17, 49, 1, 2, 2]
private theorem bfs147 : bfsCheck 10 (adjData adj147) (witnessData witness147) = true := Eq.refl true
private theorem scores147 : scoresCheck 10 2 (witnessData witness147) scaled147.toList = true := Eq.refl true
private theorem margin147 : marginCheck 10 (adjData adj147) scaled147.toList = true := Eq.refl true
private def vertices147 : Vector code147.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code147.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩]
private def edges147 : List (code147.Vertex × code147.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code147.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code147.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing147 : MostafaCompact.increasing (vertices147.toList.map (vertexKey code147)) = true := Eq.refl true
private theorem verticesChecked147 : (letI := codeOrder code147; vertexVector code147.Vertex) = vertices147 :=
  vertexVector_of_increasing code147 vertices147 increasing147
private theorem edgesChecked147 : ((orderedEdges code147) == edges147) = true := Eq.refl true
private theorem adjRaw147 : ((predecessorsFrom code147 vertices147 edges147).toList == adj147.toList) = true := Eq.refl true
private theorem adjChecked147 : (letI := codeOrder code147; indexedPredecessors code147.graph) = adj147 := by
  rw [← predecessorsFrom_eq, verticesChecked147, beq_iff_eq.mp edgesChecked147]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw147)
private theorem checked147 :
    4 * codeD code147 < (Fintype.card code147.Vertex - 6) * codeC code147 :=
  MostafaFinal.strict_of_compact code147 adj147 witness147 scaled147 2
    adjChecked147.symm bfs147 scores147 margin147

private theorem key147 : MostafaFinal.ScoresOn 5 [[65, 321, 561, 562, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code147 [65, 321, 561, 562, 576, 832] (Eq.refl [65, 321, 561, 562, 576, 832]) (by decide) (by decide +kernel) checked147


private def code148 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 2, 0, 2, 0, 0].get⟩
private def adj148 : Vector (List (Fin 10)) 10 := #v[[1], [0, 7], [4], [5, 7, 8], [2, 6], [3, 7, 9], [4, 7], [1, 3, 5, 6], [3, 9], [5, 8]]
private def witness148 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled148 : Vector Nat 10 := #v[0, 16, 0, 13, 16, 13, 28, 52, 1, 1]
private theorem bfs148 : bfsCheck 10 (adjData adj148) (witnessData witness148) = true := Eq.refl true
private theorem scores148 : scoresCheck 10 2 (witnessData witness148) scaled148.toList = true := Eq.refl true
private theorem margin148 : marginCheck 10 (adjData adj148) scaled148.toList = true := Eq.refl true
private def vertices148 : Vector code148.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code148.extra 3))⟩]
private def edges148 : List (code148.Vertex × code148.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code148.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code148.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code148.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code148.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing148 : MostafaCompact.increasing (vertices148.toList.map (vertexKey code148)) = true := Eq.refl true
private theorem verticesChecked148 : (letI := codeOrder code148; vertexVector code148.Vertex) = vertices148 :=
  vertexVector_of_increasing code148 vertices148 increasing148
private theorem edgesChecked148 : ((orderedEdges code148) == edges148) = true := Eq.refl true
private theorem adjRaw148 : ((predecessorsFrom code148 vertices148 edges148).toList == adj148.toList) = true := Eq.refl true
private theorem adjChecked148 : (letI := codeOrder code148; indexedPredecessors code148.graph) = adj148 := by
  rw [← predecessorsFrom_eq, verticesChecked148, beq_iff_eq.mp edgesChecked148]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw148)
private theorem checked148 :
    4 * codeD code148 < (Fintype.card code148.Vertex - 6) * codeC code148 :=
  MostafaFinal.strict_of_compact code148 adj148 witness148 scaled148 2
    adjChecked148.symm bfs148 scores148 margin148

private theorem key148 : MostafaFinal.ScoresOn 5 [[65, 322, 560, 562, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code148 [65, 322, 560, 562, 576, 832] (Eq.refl [65, 322, 560, 562, 576, 832]) (by decide) (by decide +kernel) checked148


private def code149 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 2, 1, 1, 0, 0].get⟩
private def adj149 : Vector (List (Fin 10)) 10 := #v[[1], [0, 7], [4], [7, 8, 9], [2, 6], [7, 8, 9], [4, 7], [1, 3, 5, 6], [3, 5], [3, 5]]
private def witness149 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 2)], #v[(1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2)], #v[(5, 1), (4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (0, 1), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(3, 1), (2, 1), (4, 1), (2, 3), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 2)], #v[(4, 2), (3, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (2, 2)], #v[(4, 2), (3, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (2, 2), (2, 2), (0, 1)]]
private def scaled149 : Vector Nat 10 := #v[0, 48, 0, 39, 48, 39, 84, 158, 2, 2]
private theorem bfs149 : bfsCheck 10 (adjData adj149) (witnessData witness149) = true := Eq.refl true
private theorem scores149 : scoresCheck 10 6 (witnessData witness149) scaled149.toList = true := Eq.refl true
private theorem margin149 : marginCheck 10 (adjData adj149) scaled149.toList = true := Eq.refl true
private def vertices149 : Vector code149.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩]
private def edges149 : List (code149.Vertex × code149.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code149.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code149.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]
private theorem increasing149 : MostafaCompact.increasing (vertices149.toList.map (vertexKey code149)) = true := Eq.refl true
private theorem verticesChecked149 : (letI := codeOrder code149; vertexVector code149.Vertex) = vertices149 :=
  vertexVector_of_increasing code149 vertices149 increasing149
private theorem edgesChecked149 : ((orderedEdges code149) == edges149) = true := Eq.refl true
private theorem adjRaw149 : ((predecessorsFrom code149 vertices149 edges149).toList == adj149.toList) = true := Eq.refl true
private theorem adjChecked149 : (letI := codeOrder code149; indexedPredecessors code149.graph) = adj149 := by
  rw [← predecessorsFrom_eq, verticesChecked149, beq_iff_eq.mp edgesChecked149]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw149)
private theorem checked149 :
    4 * codeD code149 < (Fintype.card code149.Vertex - 6) * codeC code149 :=
  MostafaFinal.strict_of_compact code149 adj149 witness149 scaled149 6
    adjChecked149.symm bfs149 scores149 margin149

private theorem key149 : MostafaFinal.ScoresOn 5 [[65, 322, 561, 561, 576, 832]] :=
  MostafaFinal.scoresOn_singleton_of_serial code149 [65, 322, 561, 561, 576, 832] (Eq.refl [65, 322, 561, 561, 576, 832]) (by decide) (by decide +kernel) checked149

def keys : List (List ℕ) := [[64, 322, 560, 562, 576, 833],
  [64, 322, 560, 563, 576, 832],
  [64, 322, 561, 561, 576, 833],
  [64, 322, 561, 562, 576, 832],
  [64, 323, 560, 562, 576, 832],
  [64, 323, 561, 561, 576, 832],
  [65, 321, 560, 562, 576, 833],
  [65, 321, 560, 563, 576, 832],
  [65, 321, 561, 561, 576, 833],
  [65, 321, 561, 562, 576, 832],
  [65, 322, 560, 562, 576, 832],
  [65, 322, 561, 561, 576, 832]]

theorem all_strict : MostafaFinal.ScoresOn 5 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key138, MostafaFinal.scoresOn_append.mpr
        ⟨key139, MostafaFinal.scoresOn_append.mpr
          ⟨key140, MostafaFinal.scoresOn_append.mpr
            ⟨key141, MostafaFinal.scoresOn_append.mpr
              ⟨key142, MostafaFinal.scoresOn_append.mpr
                ⟨key143, MostafaFinal.scoresOn_append.mpr
                  ⟨key144, MostafaFinal.scoresOn_append.mpr
                    ⟨key145, MostafaFinal.scoresOn_append.mpr
                      ⟨key146, MostafaFinal.scoresOn_append.mpr
                        ⟨key147, MostafaFinal.scoresOn_append.mpr
                          ⟨key148, key149⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit5At138N12
