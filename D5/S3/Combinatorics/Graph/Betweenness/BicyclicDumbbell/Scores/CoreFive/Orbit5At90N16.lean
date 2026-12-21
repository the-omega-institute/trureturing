/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At90N16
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
namespace Orbit5At90N16

private def code90 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 1, 1, 1, 1].get⟩
private def adj90 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 6, 7], [6, 8, 9], [2, 7, 8, 9], [3, 4], [3, 5], [4, 5], [4, 5]]
private def witness90 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 2), (5, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 2), (1, 1), (4, 3), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 2), (1, 1), (3, 3), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (3, 3), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 3), (1, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled90 : Vector Nat 10 := #v[0, 48, 0, 96, 41, 85, 38, 58, 12, 12]
private theorem bfs90 : bfsCheck 10 (adjData adj90) (witnessData witness90) = true := Eq.refl true
private theorem scores90 : scoresCheck 10 6 (witnessData witness90) scaled90.toList = true := Eq.refl true
private theorem margin90 : marginCheck 10 (adjData adj90) scaled90.toList = true := Eq.refl true
private def vertices90 : Vector code90.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩]
private def edges90 : List (code90.Vertex × code90.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩, Sum.inl 4)]
private theorem increasing90 : MostafaCompact.increasing (vertices90.toList.map (vertexKey code90)) = true := Eq.refl true
private theorem verticesChecked90 : (letI := codeOrder code90; vertexVector code90.Vertex) = vertices90 :=
  vertexVector_of_increasing code90 vertices90 increasing90
private theorem edgesChecked90 : ((orderedEdges code90) == edges90) = true := Eq.refl true
private theorem adjRaw90 : ((predecessorsFrom code90 vertices90 edges90).toList == adj90.toList) = true := Eq.refl true
private theorem adjChecked90 : (letI := codeOrder code90; indexedPredecessors code90.graph) = adj90 := by
  rw [← predecessorsFrom_eq, verticesChecked90, beq_iff_eq.mp edgesChecked90]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw90)
private theorem checked90 :
    4 * codeD code90 < (Fintype.card code90.Vertex - 6) * codeC code90 :=
  MostafaFinal.strict_of_compact code90 adj90 witness90 scaled90 6
    adjChecked90.symm bfs90 scores90 margin90

private theorem key90 : MostafaFinal.ScoresOn 5 [[33, 320, 561, 577, 833, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code90 [33, 320, 561, 577, 833, 833] (Eq.refl [33, 320, 561, 577, 833, 833]) (by decide) (by decide +kernel) checked90


private def code91 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 2, 0, 0, 2].get⟩
private def adj91 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 5, 6], [5, 7, 8], [2, 3, 4, 9], [3, 7], [4, 6], [4, 9], [5, 8]]
private def witness91 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (3, 2), (1, 1), (2, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (2, 2), (1, 1), (3, 1), (3, 2), (1, 1), (0, 1)]]
private def scaled91 : Vector Nat 10 := #v[0, 16, 0, 34, 15, 38, 6, 4, 2, 5]
private theorem bfs91 : bfsCheck 10 (adjData adj91) (witnessData witness91) = true := Eq.refl true
private theorem scores91 : scoresCheck 10 2 (witnessData witness91) scaled91.toList = true := Eq.refl true
private theorem margin91 : marginCheck 10 (adjData adj91) scaled91.toList = true := Eq.refl true
private def vertices91 : Vector code91.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code91.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code91.extra 5))⟩]
private def edges91 : List (code91.Vertex × code91.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code91.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code91.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code91.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code91.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code91.extra 5))⟩, Sum.inl 4)]
private theorem increasing91 : MostafaCompact.increasing (vertices91.toList.map (vertexKey code91)) = true := Eq.refl true
private theorem verticesChecked91 : (letI := codeOrder code91; vertexVector code91.Vertex) = vertices91 :=
  vertexVector_of_increasing code91 vertices91 increasing91
private theorem edgesChecked91 : ((orderedEdges code91) == edges91) = true := Eq.refl true
private theorem adjRaw91 : ((predecessorsFrom code91 vertices91 edges91).toList == adj91.toList) = true := Eq.refl true
private theorem adjChecked91 : (letI := codeOrder code91; indexedPredecessors code91.graph) = adj91 := by
  rw [← predecessorsFrom_eq, verticesChecked91, beq_iff_eq.mp edgesChecked91]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw91)
private theorem checked91 :
    4 * codeD code91 < (Fintype.card code91.Vertex - 6) * codeC code91 :=
  MostafaFinal.strict_of_compact code91 adj91 witness91 scaled91 2
    adjChecked91.symm bfs91 scores91 margin91

private theorem key91 : MostafaFinal.ScoresOn 5 [[33, 320, 562, 576, 832, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code91 [33, 320, 562, 576, 832, 834] (Eq.refl [33, 320, 562, 576, 832, 834]) (by decide) (by decide +kernel) checked91


private def code92 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 2, 0, 1, 1].get⟩
private def adj92 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 5, 6], [7, 8, 9], [2, 3, 8, 9], [3, 7], [4, 6], [4, 5], [4, 5]]
private def witness92 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 3), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 3), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 3), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(5, 3), (4, 3), (3, 2), (3, 3), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 3), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (1, 1), (3, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]
private def scaled92 : Vector Nat 10 := #v[0, 48, 0, 106, 29, 105, 28, 18, 16, 16]
private theorem bfs92 : bfsCheck 10 (adjData adj92) (witnessData witness92) = true := Eq.refl true
private theorem scores92 : scoresCheck 10 6 (witnessData witness92) scaled92.toList = true := Eq.refl true
private theorem margin92 : marginCheck 10 (adjData adj92) scaled92.toList = true := Eq.refl true
private def vertices92 : Vector code92.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩]
private def edges92 : List (code92.Vertex × code92.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code92.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩, Sum.inl 4)]
private theorem increasing92 : MostafaCompact.increasing (vertices92.toList.map (vertexKey code92)) = true := Eq.refl true
private theorem verticesChecked92 : (letI := codeOrder code92; vertexVector code92.Vertex) = vertices92 :=
  vertexVector_of_increasing code92 vertices92 increasing92
private theorem edgesChecked92 : ((orderedEdges code92) == edges92) = true := Eq.refl true
private theorem adjRaw92 : ((predecessorsFrom code92 vertices92 edges92).toList == adj92.toList) = true := Eq.refl true
private theorem adjChecked92 : (letI := codeOrder code92; indexedPredecessors code92.graph) = adj92 := by
  rw [← predecessorsFrom_eq, verticesChecked92, beq_iff_eq.mp edgesChecked92]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw92)
private theorem checked92 :
    4 * codeD code92 < (Fintype.card code92.Vertex - 6) * codeC code92 :=
  MostafaFinal.strict_of_compact code92 adj92 witness92 scaled92 6
    adjChecked92.symm bfs92 scores92 margin92

private theorem key92 : MostafaFinal.ScoresOn 5 [[33, 320, 562, 576, 833, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code92 [33, 320, 562, 576, 833, 833] (Eq.refl [33, 320, 562, 576, 833, 833]) (by decide) (by decide +kernel) checked92


private def code93 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 0, 0, 0, 3].get⟩
private def adj93 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 6], [2, 6], [3, 6, 7], [3, 4, 5, 9], [5, 8], [7, 9], [6, 8]]
private def witness93 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled93 : Vector Nat 10 := #v[0, 16, 0, 28, 16, 15, 39, 5, 2, 9]
private theorem bfs93 : bfsCheck 10 (adjData adj93) (witnessData witness93) = true := Eq.refl true
private theorem scores93 : scoresCheck 10 2 (witnessData witness93) scaled93.toList = true := Eq.refl true
private theorem margin93 : marginCheck 10 (adjData adj93) scaled93.toList = true := Eq.refl true
private def vertices93 : Vector code93.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code93.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code93.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code93.extra 5))⟩]
private def edges93 : List (code93.Vertex × code93.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code93.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code93.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code93.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code93.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code93.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code93.extra 5))⟩, Sum.inl 4)]
private theorem increasing93 : MostafaCompact.increasing (vertices93.toList.map (vertexKey code93)) = true := Eq.refl true
private theorem verticesChecked93 : (letI := codeOrder code93; vertexVector code93.Vertex) = vertices93 :=
  vertexVector_of_increasing code93 vertices93 increasing93
private theorem edgesChecked93 : ((orderedEdges code93) == edges93) = true := Eq.refl true
private theorem adjRaw93 : ((predecessorsFrom code93 vertices93 edges93).toList == adj93.toList) = true := Eq.refl true
private theorem adjChecked93 : (letI := codeOrder code93; indexedPredecessors code93.graph) = adj93 := by
  rw [← predecessorsFrom_eq, verticesChecked93, beq_iff_eq.mp edgesChecked93]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw93)
private theorem checked93 :
    4 * codeD code93 < (Fintype.card code93.Vertex - 6) * codeC code93 :=
  MostafaFinal.strict_of_compact code93 adj93 witness93 scaled93 2
    adjChecked93.symm bfs93 scores93 margin93

private theorem key93 : MostafaFinal.ScoresOn 5 [[33, 321, 560, 576, 832, 835]] :=
  MostafaFinal.scoresOn_singleton_of_serial code93 [33, 321, 560, 576, 832, 835] (Eq.refl [33, 321, 560, 576, 832, 835]) (by decide) (by decide +kernel) checked93


private def code94 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 0, 0, 1, 2].get⟩
private def adj94 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 6], [2, 6], [3, 7, 8], [3, 4, 7, 9], [5, 6], [5, 9], [6, 8]]
private def witness94 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled94 : Vector Nat 10 := #v[0, 16, 0, 31, 16, 11, 39, 3, 2, 6]
private theorem bfs94 : bfsCheck 10 (adjData adj94) (witnessData witness94) = true := Eq.refl true
private theorem scores94 : scoresCheck 10 2 (witnessData witness94) scaled94.toList = true := Eq.refl true
private theorem margin94 : marginCheck 10 (adjData adj94) scaled94.toList = true := Eq.refl true
private def vertices94 : Vector code94.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code94.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code94.extra 5))⟩]
private def edges94 : List (code94.Vertex × code94.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code94.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code94.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code94.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code94.extra 5))⟩, Sum.inl 4)]
private theorem increasing94 : MostafaCompact.increasing (vertices94.toList.map (vertexKey code94)) = true := Eq.refl true
private theorem verticesChecked94 : (letI := codeOrder code94; vertexVector code94.Vertex) = vertices94 :=
  vertexVector_of_increasing code94 vertices94 increasing94
private theorem edgesChecked94 : ((orderedEdges code94) == edges94) = true := Eq.refl true
private theorem adjRaw94 : ((predecessorsFrom code94 vertices94 edges94).toList == adj94.toList) = true := Eq.refl true
private theorem adjChecked94 : (letI := codeOrder code94; indexedPredecessors code94.graph) = adj94 := by
  rw [← predecessorsFrom_eq, verticesChecked94, beq_iff_eq.mp edgesChecked94]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw94)
private theorem checked94 :
    4 * codeD code94 < (Fintype.card code94.Vertex - 6) * codeC code94 :=
  MostafaFinal.strict_of_compact code94 adj94 witness94 scaled94 2
    adjChecked94.symm bfs94 scores94 margin94

private theorem key94 : MostafaFinal.ScoresOn 5 [[33, 321, 560, 576, 833, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code94 [33, 321, 560, 576, 833, 834] (Eq.refl [33, 321, 560, 576, 833, 834]) (by decide) (by decide +kernel) checked94


private def code95 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 0, 1, 0, 2].get⟩
private def adj95 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 7], [2, 6], [3, 6, 8], [4, 5, 7, 9], [3, 6], [5, 9], [6, 8]]
private def witness95 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (5, 2), (3, 1), (4, 2), (3, 1), (4, 1), (5, 3)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (3, 2), (2, 1), (3, 1), (4, 3)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1), (2, 1), (3, 3)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 2), (3, 3), (0, 1), (1, 1)], #v[(5, 3), (4, 3), (3, 1), (3, 3), (2, 1), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled95 : Vector Nat 10 := #v[0, 48, 0, 89, 48, 70, 112, 33, 9, 11]
private theorem bfs95 : bfsCheck 10 (adjData adj95) (witnessData witness95) = true := Eq.refl true
private theorem scores95 : scoresCheck 10 6 (witnessData witness95) scaled95.toList = true := Eq.refl true
private theorem margin95 : marginCheck 10 (adjData adj95) scaled95.toList = true := Eq.refl true
private def vertices95 : Vector code95.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code95.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code95.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code95.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code95.extra 5))⟩]
private def edges95 : List (code95.Vertex × code95.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code95.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code95.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code95.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code95.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code95.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code95.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code95.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code95.extra 5))⟩, Sum.inl 4)]
private theorem increasing95 : MostafaCompact.increasing (vertices95.toList.map (vertexKey code95)) = true := Eq.refl true
private theorem verticesChecked95 : (letI := codeOrder code95; vertexVector code95.Vertex) = vertices95 :=
  vertexVector_of_increasing code95 vertices95 increasing95
private theorem edgesChecked95 : ((orderedEdges code95) == edges95) = true := Eq.refl true
private theorem adjRaw95 : ((predecessorsFrom code95 vertices95 edges95).toList == adj95.toList) = true := Eq.refl true
private theorem adjChecked95 : (letI := codeOrder code95; indexedPredecessors code95.graph) = adj95 := by
  rw [← predecessorsFrom_eq, verticesChecked95, beq_iff_eq.mp edgesChecked95]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw95)
private theorem checked95 :
    4 * codeD code95 < (Fintype.card code95.Vertex - 6) * codeC code95 :=
  MostafaFinal.strict_of_compact code95 adj95 witness95 scaled95 6
    adjChecked95.symm bfs95 scores95 margin95

private theorem key95 : MostafaFinal.ScoresOn 5 [[33, 321, 560, 577, 832, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code95 [33, 321, 560, 577, 832, 834] (Eq.refl [33, 321, 560, 577, 832, 834]) (by decide) (by decide +kernel) checked95


private def code96 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 0, 1, 1, 1].get⟩
private def adj96 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 7], [2, 6], [3, 8, 9], [4, 7, 8, 9], [3, 6], [5, 6], [5, 6]]
private def witness96 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled96 : Vector Nat 10 := #v[0, 16, 0, 30, 16, 13, 33, 18, 3, 3]
private theorem bfs96 : bfsCheck 10 (adjData adj96) (witnessData witness96) = true := Eq.refl true
private theorem scores96 : scoresCheck 10 2 (witnessData witness96) scaled96.toList = true := Eq.refl true
private theorem margin96 : marginCheck 10 (adjData adj96) scaled96.toList = true := Eq.refl true
private def vertices96 : Vector code96.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code96.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code96.extra 5))⟩]
private def edges96 : List (code96.Vertex × code96.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code96.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code96.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code96.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code96.extra 5))⟩, Sum.inl 4)]
private theorem increasing96 : MostafaCompact.increasing (vertices96.toList.map (vertexKey code96)) = true := Eq.refl true
private theorem verticesChecked96 : (letI := codeOrder code96; vertexVector code96.Vertex) = vertices96 :=
  vertexVector_of_increasing code96 vertices96 increasing96
private theorem edgesChecked96 : ((orderedEdges code96) == edges96) = true := Eq.refl true
private theorem adjRaw96 : ((predecessorsFrom code96 vertices96 edges96).toList == adj96.toList) = true := Eq.refl true
private theorem adjChecked96 : (letI := codeOrder code96; indexedPredecessors code96.graph) = adj96 := by
  rw [← predecessorsFrom_eq, verticesChecked96, beq_iff_eq.mp edgesChecked96]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw96)
private theorem checked96 :
    4 * codeD code96 < (Fintype.card code96.Vertex - 6) * codeC code96 :=
  MostafaFinal.strict_of_compact code96 adj96 witness96 scaled96 2
    adjChecked96.symm bfs96 scores96 margin96

private theorem key96 : MostafaFinal.ScoresOn 5 [[33, 321, 560, 577, 833, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code96 [33, 321, 560, 577, 833, 833] (Eq.refl [33, 321, 560, 577, 833, 833]) (by decide) (by decide +kernel) checked96


private def code97 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 1, 0, 0, 2].get⟩
private def adj97 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 7], [2, 6], [6, 7, 8], [3, 4, 5, 9], [3, 5], [5, 9], [6, 8]]
private def witness97 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (3, 1), (5, 3), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (4, 3), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 3), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1)], #v[(4, 2), (3, 2), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 2), (1, 1), (2, 2), (0, 1), (2, 1), (3, 3)], #v[(5, 3), (4, 3), (4, 2), (3, 3), (3, 2), (1, 1), (2, 2), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 2), (1, 1), (3, 3), (1, 1), (0, 1)]]
private def scaled97 : Vector Nat 10 := #v[0, 48, 0, 95, 48, 40, 130, 15, 5, 15]
private theorem bfs97 : bfsCheck 10 (adjData adj97) (witnessData witness97) = true := Eq.refl true
private theorem scores97 : scoresCheck 10 6 (witnessData witness97) scaled97.toList = true := Eq.refl true
private theorem margin97 : marginCheck 10 (adjData adj97) scaled97.toList = true := Eq.refl true
private def vertices97 : Vector code97.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code97.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code97.extra 5))⟩]
private def edges97 : List (code97.Vertex × code97.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code97.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code97.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code97.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code97.extra 5))⟩, Sum.inl 4)]
private theorem increasing97 : MostafaCompact.increasing (vertices97.toList.map (vertexKey code97)) = true := Eq.refl true
private theorem verticesChecked97 : (letI := codeOrder code97; vertexVector code97.Vertex) = vertices97 :=
  vertexVector_of_increasing code97 vertices97 increasing97
private theorem edgesChecked97 : ((orderedEdges code97) == edges97) = true := Eq.refl true
private theorem adjRaw97 : ((predecessorsFrom code97 vertices97 edges97).toList == adj97.toList) = true := Eq.refl true
private theorem adjChecked97 : (letI := codeOrder code97; indexedPredecessors code97.graph) = adj97 := by
  rw [← predecessorsFrom_eq, verticesChecked97, beq_iff_eq.mp edgesChecked97]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw97)
private theorem checked97 :
    4 * codeD code97 < (Fintype.card code97.Vertex - 6) * codeC code97 :=
  MostafaFinal.strict_of_compact code97 adj97 witness97 scaled97 6
    adjChecked97.symm bfs97 scores97 margin97

private theorem key97 : MostafaFinal.ScoresOn 5 [[33, 321, 561, 576, 832, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code97 [33, 321, 561, 576, 832, 834] (Eq.refl [33, 321, 561, 576, 832, 834]) (by decide) (by decide +kernel) checked97


private def code98 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 1, 0, 1, 1].get⟩
private def adj98 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 7], [2, 6], [7, 8, 9], [3, 4, 8, 9], [3, 5], [5, 6], [5, 6]]
private def witness98 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled98 : Vector Nat 10 := #v[0, 16, 0, 34, 16, 5, 41, 6, 3, 3]
private theorem bfs98 : bfsCheck 10 (adjData adj98) (witnessData witness98) = true := Eq.refl true
private theorem scores98 : scoresCheck 10 2 (witnessData witness98) scaled98.toList = true := Eq.refl true
private theorem margin98 : marginCheck 10 (adjData adj98) scaled98.toList = true := Eq.refl true
private def vertices98 : Vector code98.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code98.extra 5))⟩]
private def edges98 : List (code98.Vertex × code98.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code98.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code98.extra 5))⟩, Sum.inl 4)]
private theorem increasing98 : MostafaCompact.increasing (vertices98.toList.map (vertexKey code98)) = true := Eq.refl true
private theorem verticesChecked98 : (letI := codeOrder code98; vertexVector code98.Vertex) = vertices98 :=
  vertexVector_of_increasing code98 vertices98 increasing98
private theorem edgesChecked98 : ((orderedEdges code98) == edges98) = true := Eq.refl true
private theorem adjRaw98 : ((predecessorsFrom code98 vertices98 edges98).toList == adj98.toList) = true := Eq.refl true
private theorem adjChecked98 : (letI := codeOrder code98; indexedPredecessors code98.graph) = adj98 := by
  rw [← predecessorsFrom_eq, verticesChecked98, beq_iff_eq.mp edgesChecked98]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw98)
private theorem checked98 :
    4 * codeD code98 < (Fintype.card code98.Vertex - 6) * codeC code98 :=
  MostafaFinal.strict_of_compact code98 adj98 witness98 scaled98 2
    adjChecked98.symm bfs98 scores98 margin98

private theorem key98 : MostafaFinal.ScoresOn 5 [[33, 321, 561, 576, 833, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code98 [33, 321, 561, 576, 833, 833] (Eq.refl [33, 321, 561, 576, 833, 833]) (by decide) (by decide +kernel) checked98


private def code99 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 2, 0, 0, 0, 2].get⟩
private def adj99 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 7], [2, 6], [3, 7, 8], [4, 7], [3, 5, 6, 9], [5, 9], [7, 8]]
private def witness99 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (5, 2), (2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1)]]
private def scaled99 : Vector Nat 10 := #v[0, 16, 0, 28, 16, 10, 28, 43, 1, 4]
private theorem bfs99 : bfsCheck 10 (adjData adj99) (witnessData witness99) = true := Eq.refl true
private theorem scores99 : scoresCheck 10 2 (witnessData witness99) scaled99.toList = true := Eq.refl true
private theorem margin99 : marginCheck 10 (adjData adj99) scaled99.toList = true := Eq.refl true
private def vertices99 : Vector code99.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code99.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code99.extra 1))⟩, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code99.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code99.extra 5))⟩]
private def edges99 : List (code99.Vertex × code99.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code99.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code99.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code99.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code99.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code99.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code99.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code99.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code99.extra 5))⟩, Sum.inl 4)]
private theorem increasing99 : MostafaCompact.increasing (vertices99.toList.map (vertexKey code99)) = true := Eq.refl true
private theorem verticesChecked99 : (letI := codeOrder code99; vertexVector code99.Vertex) = vertices99 :=
  vertexVector_of_increasing code99 vertices99 increasing99
private theorem edgesChecked99 : ((orderedEdges code99) == edges99) = true := Eq.refl true
private theorem adjRaw99 : ((predecessorsFrom code99 vertices99 edges99).toList == adj99.toList) = true := Eq.refl true
private theorem adjChecked99 : (letI := codeOrder code99; indexedPredecessors code99.graph) = adj99 := by
  rw [← predecessorsFrom_eq, verticesChecked99, beq_iff_eq.mp edgesChecked99]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw99)
private theorem checked99 :
    4 * codeD code99 < (Fintype.card code99.Vertex - 6) * codeC code99 :=
  MostafaFinal.strict_of_compact code99 adj99 witness99 scaled99 2
    adjChecked99.symm bfs99 scores99 margin99

private theorem key99 : MostafaFinal.ScoresOn 5 [[33, 322, 560, 576, 832, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code99 [33, 322, 560, 576, 832, 834] (Eq.refl [33, 322, 560, 576, 832, 834]) (by decide) (by decide +kernel) checked99


private def code100 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 2, 0, 0, 1, 1].get⟩
private def adj100 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 7], [2, 6], [3, 8, 9], [4, 7], [3, 6, 8, 9], [5, 7], [5, 7]]
private def witness100 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (4, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 3), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (5, 3), (1, 1), (4, 3), (0, 1), (3, 3), (2, 3), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 3), (1, 1), (0, 1), (1, 1), (1, 1)], #v[(4, 2), (3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2)], #v[(4, 2), (3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1)]]
private def scaled100 : Vector Nat 10 := #v[0, 48, 0, 92, 48, 21, 84, 129, 8, 8]
private theorem bfs100 : bfsCheck 10 (adjData adj100) (witnessData witness100) = true := Eq.refl true
private theorem scores100 : scoresCheck 10 6 (witnessData witness100) scaled100.toList = true := Eq.refl true
private theorem margin100 : marginCheck 10 (adjData adj100) scaled100.toList = true := Eq.refl true
private def vertices100 : Vector code100.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code100.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code100.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code100.extra 5))⟩]
private def edges100 : List (code100.Vertex × code100.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code100.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code100.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code100.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code100.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code100.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code100.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code100.extra 5))⟩, Sum.inl 4)]
private theorem increasing100 : MostafaCompact.increasing (vertices100.toList.map (vertexKey code100)) = true := Eq.refl true
private theorem verticesChecked100 : (letI := codeOrder code100; vertexVector code100.Vertex) = vertices100 :=
  vertexVector_of_increasing code100 vertices100 increasing100
private theorem edgesChecked100 : ((orderedEdges code100) == edges100) = true := Eq.refl true
private theorem adjRaw100 : ((predecessorsFrom code100 vertices100 edges100).toList == adj100.toList) = true := Eq.refl true
private theorem adjChecked100 : (letI := codeOrder code100; indexedPredecessors code100.graph) = adj100 := by
  rw [← predecessorsFrom_eq, verticesChecked100, beq_iff_eq.mp edgesChecked100]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw100)
private theorem checked100 :
    4 * codeD code100 < (Fintype.card code100.Vertex - 6) * codeC code100 :=
  MostafaFinal.strict_of_compact code100 adj100 witness100 scaled100 6
    adjChecked100.symm bfs100 scores100 margin100

private theorem key100 : MostafaFinal.ScoresOn 5 [[33, 322, 560, 576, 833, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code100 [33, 322, 560, 576, 833, 833] (Eq.refl [33, 322, 560, 576, 833, 833]) (by decide) (by decide +kernel) checked100


private def code101 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 0, 0, 0, 3].get⟩
private def adj101 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 5, 6], [4, 6, 7], [2, 4, 5, 9], [5, 8], [7, 9], [6, 8]]
private def witness101 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled101 : Vector Nat 10 := #v[0, 16, 0, 28, 36, 16, 30, 6, 2, 8]
private theorem bfs101 : bfsCheck 10 (adjData adj101) (witnessData witness101) = true := Eq.refl true
private theorem scores101 : scoresCheck 10 2 (witnessData witness101) scaled101.toList = true := Eq.refl true
private theorem margin101 : marginCheck 10 (adjData adj101) scaled101.toList = true := Eq.refl true
private def vertices101 : Vector code101.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code101.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code101.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code101.extra 5))⟩]
private def edges101 : List (code101.Vertex × code101.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code101.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code101.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code101.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code101.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code101.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code101.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code101.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code101.extra 5))⟩, Sum.inl 4)]
private theorem increasing101 : MostafaCompact.increasing (vertices101.toList.map (vertexKey code101)) = true := Eq.refl true
private theorem verticesChecked101 : (letI := codeOrder code101; vertexVector code101.Vertex) = vertices101 :=
  vertexVector_of_increasing code101 vertices101 increasing101
private theorem edgesChecked101 : ((orderedEdges code101) == edges101) = true := Eq.refl true
private theorem adjRaw101 : ((predecessorsFrom code101 vertices101 edges101).toList == adj101.toList) = true := Eq.refl true
private theorem adjChecked101 : (letI := codeOrder code101; indexedPredecessors code101.graph) = adj101 := by
  rw [← predecessorsFrom_eq, verticesChecked101, beq_iff_eq.mp edgesChecked101]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw101)
private theorem checked101 :
    4 * codeD code101 < (Fintype.card code101.Vertex - 6) * codeC code101 :=
  MostafaFinal.strict_of_compact code101 adj101 witness101 scaled101 2
    adjChecked101.symm bfs101 scores101 margin101

private theorem key101 : MostafaFinal.ScoresOn 5 [[34, 320, 560, 576, 832, 835]] :=
  MostafaFinal.scoresOn_singleton_of_serial code101 [34, 320, 560, 576, 832, 835] (Eq.refl [34, 320, 560, 576, 832, 835]) (by decide) (by decide +kernel) checked101


private def code102 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 0, 0, 1, 2].get⟩
private def adj102 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 5, 6], [4, 7, 8], [2, 4, 7, 9], [5, 6], [5, 9], [6, 8]]
private def witness102 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled102 : Vector Nat 10 := #v[0, 16, 0, 28, 38, 14, 30, 2, 2, 4]
private theorem bfs102 : bfsCheck 10 (adjData adj102) (witnessData witness102) = true := Eq.refl true
private theorem scores102 : scoresCheck 10 2 (witnessData witness102) scaled102.toList = true := Eq.refl true
private theorem margin102 : marginCheck 10 (adjData adj102) scaled102.toList = true := Eq.refl true
private def vertices102 : Vector code102.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code102.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code102.extra 5))⟩]
private def edges102 : List (code102.Vertex × code102.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code102.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code102.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code102.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code102.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code102.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code102.extra 5))⟩, Sum.inl 4)]
private theorem increasing102 : MostafaCompact.increasing (vertices102.toList.map (vertexKey code102)) = true := Eq.refl true
private theorem verticesChecked102 : (letI := codeOrder code102; vertexVector code102.Vertex) = vertices102 :=
  vertexVector_of_increasing code102 vertices102 increasing102
private theorem edgesChecked102 : ((orderedEdges code102) == edges102) = true := Eq.refl true
private theorem adjRaw102 : ((predecessorsFrom code102 vertices102 edges102).toList == adj102.toList) = true := Eq.refl true
private theorem adjChecked102 : (letI := codeOrder code102; indexedPredecessors code102.graph) = adj102 := by
  rw [← predecessorsFrom_eq, verticesChecked102, beq_iff_eq.mp edgesChecked102]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw102)
private theorem checked102 :
    4 * codeD code102 < (Fintype.card code102.Vertex - 6) * codeC code102 :=
  MostafaFinal.strict_of_compact code102 adj102 witness102 scaled102 2
    adjChecked102.symm bfs102 scores102 margin102

private theorem key102 : MostafaFinal.ScoresOn 5 [[34, 320, 560, 576, 833, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code102 [34, 320, 560, 576, 833, 834] (Eq.refl [34, 320, 560, 576, 833, 834]) (by decide) (by decide +kernel) checked102


private def code103 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 0, 1, 0, 2].get⟩
private def adj103 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 5, 7], [4, 6, 8], [2, 5, 7, 9], [4, 6], [5, 9], [6, 8]]
private def witness103 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 3)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 3)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (2, 2), (3, 3), (0, 1), (1, 1)], #v[(6, 3), (5, 3), (2, 1), (4, 3), (3, 3), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled103 : Vector Nat 10 := #v[0, 48, 0, 84, 113, 74, 80, 32, 11, 8]
private theorem bfs103 : bfsCheck 10 (adjData adj103) (witnessData witness103) = true := Eq.refl true
private theorem scores103 : scoresCheck 10 6 (witnessData witness103) scaled103.toList = true := Eq.refl true
private theorem margin103 : marginCheck 10 (adjData adj103) scaled103.toList = true := Eq.refl true
private def vertices103 : Vector code103.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code103.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩]
private def edges103 : List (code103.Vertex × code103.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code103.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code103.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code103.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code103.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inl 4)]
private theorem increasing103 : MostafaCompact.increasing (vertices103.toList.map (vertexKey code103)) = true := Eq.refl true
private theorem verticesChecked103 : (letI := codeOrder code103; vertexVector code103.Vertex) = vertices103 :=
  vertexVector_of_increasing code103 vertices103 increasing103
private theorem edgesChecked103 : ((orderedEdges code103) == edges103) = true := Eq.refl true
private theorem adjRaw103 : ((predecessorsFrom code103 vertices103 edges103).toList == adj103.toList) = true := Eq.refl true
private theorem adjChecked103 : (letI := codeOrder code103; indexedPredecessors code103.graph) = adj103 := by
  rw [← predecessorsFrom_eq, verticesChecked103, beq_iff_eq.mp edgesChecked103]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw103)
private theorem checked103 :
    4 * codeD code103 < (Fintype.card code103.Vertex - 6) * codeC code103 :=
  MostafaFinal.strict_of_compact code103 adj103 witness103 scaled103 6
    adjChecked103.symm bfs103 scores103 margin103

private theorem key103 : MostafaFinal.ScoresOn 5 [[34, 320, 560, 577, 832, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code103 [34, 320, 560, 577, 832, 834] (Eq.refl [34, 320, 560, 577, 832, 834]) (by decide) (by decide +kernel) checked103


private def code104 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 0, 1, 1, 1].get⟩
private def adj104 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 5, 7], [4, 8, 9], [2, 7, 8, 9], [4, 6], [5, 6], [5, 6]]
private def witness104 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]
private def scaled104 : Vector Nat 10 := #v[0, 16, 0, 28, 38, 17, 21, 16, 2, 2]
private theorem bfs104 : bfsCheck 10 (adjData adj104) (witnessData witness104) = true := Eq.refl true
private theorem scores104 : scoresCheck 10 2 (witnessData witness104) scaled104.toList = true := Eq.refl true
private theorem margin104 : marginCheck 10 (adjData adj104) scaled104.toList = true := Eq.refl true
private def vertices104 : Vector code104.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code104.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code104.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code104.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩]
private def edges104 : List (code104.Vertex × code104.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code104.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code104.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code104.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code104.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code104.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code104.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩, Sum.inl 4)]
private theorem increasing104 : MostafaCompact.increasing (vertices104.toList.map (vertexKey code104)) = true := Eq.refl true
private theorem verticesChecked104 : (letI := codeOrder code104; vertexVector code104.Vertex) = vertices104 :=
  vertexVector_of_increasing code104 vertices104 increasing104
private theorem edgesChecked104 : ((orderedEdges code104) == edges104) = true := Eq.refl true
private theorem adjRaw104 : ((predecessorsFrom code104 vertices104 edges104).toList == adj104.toList) = true := Eq.refl true
private theorem adjChecked104 : (letI := codeOrder code104; indexedPredecessors code104.graph) = adj104 := by
  rw [← predecessorsFrom_eq, verticesChecked104, beq_iff_eq.mp edgesChecked104]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw104)
private theorem checked104 :
    4 * codeD code104 < (Fintype.card code104.Vertex - 6) * codeC code104 :=
  MostafaFinal.strict_of_compact code104 adj104 witness104 scaled104 2
    adjChecked104.symm bfs104 scores104 margin104

private theorem key104 : MostafaFinal.ScoresOn 5 [[34, 320, 560, 577, 833, 833]] :=
  MostafaFinal.scoresOn_singleton_of_serial code104 [34, 320, 560, 577, 833, 833] (Eq.refl [34, 320, 560, 577, 833, 833]) (by decide) (by decide +kernel) checked104


private def code105 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 1, 0, 0, 2].get⟩
private def adj105 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 6, 7], [6, 7, 8], [2, 4, 5, 9], [4, 5], [5, 9], [6, 8]]
private def witness105 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (5, 2), (4, 1), (4, 1), (6, 3), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 3), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 3), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 3), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 3)], #v[(6, 3), (5, 3), (3, 2), (4, 3), (3, 3), (1, 1), (2, 2), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 2), (1, 1), (3, 3), (1, 1), (0, 1)]]
private def scaled105 : Vector Nat 10 := #v[0, 48, 0, 84, 116, 38, 107, 20, 5, 14]
private theorem bfs105 : bfsCheck 10 (adjData adj105) (witnessData witness105) = true := Eq.refl true
private theorem scores105 : scoresCheck 10 6 (witnessData witness105) scaled105.toList = true := Eq.refl true
private theorem margin105 : marginCheck 10 (adjData adj105) scaled105.toList = true := Eq.refl true
private def vertices105 : Vector code105.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code105.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code105.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code105.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code105.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code105.extra 5))⟩]
private def edges105 : List (code105.Vertex × code105.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code105.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code105.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code105.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code105.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code105.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code105.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code105.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code105.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code105.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code105.extra 5))⟩, Sum.inl 4)]
private theorem increasing105 : MostafaCompact.increasing (vertices105.toList.map (vertexKey code105)) = true := Eq.refl true
private theorem verticesChecked105 : (letI := codeOrder code105; vertexVector code105.Vertex) = vertices105 :=
  vertexVector_of_increasing code105 vertices105 increasing105
private theorem edgesChecked105 : ((orderedEdges code105) == edges105) = true := Eq.refl true
private theorem adjRaw105 : ((predecessorsFrom code105 vertices105 edges105).toList == adj105.toList) = true := Eq.refl true
private theorem adjChecked105 : (letI := codeOrder code105; indexedPredecessors code105.graph) = adj105 := by
  rw [← predecessorsFrom_eq, verticesChecked105, beq_iff_eq.mp edgesChecked105]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw105)
private theorem checked105 :
    4 * codeD code105 < (Fintype.card code105.Vertex - 6) * codeC code105 :=
  MostafaFinal.strict_of_compact code105 adj105 witness105 scaled105 6
    adjChecked105.symm bfs105 scores105 margin105

private theorem key105 : MostafaFinal.ScoresOn 5 [[34, 320, 561, 576, 832, 834]] :=
  MostafaFinal.scoresOn_singleton_of_serial code105 [34, 320, 561, 576, 832, 834] (Eq.refl [34, 320, 561, 576, 832, 834]) (by decide) (by decide +kernel) checked105

def keys : List (List ℕ) := [[33, 320, 561, 577, 833, 833],
  [33, 320, 562, 576, 832, 834],
  [33, 320, 562, 576, 833, 833],
  [33, 321, 560, 576, 832, 835],
  [33, 321, 560, 576, 833, 834],
  [33, 321, 560, 577, 832, 834],
  [33, 321, 560, 577, 833, 833],
  [33, 321, 561, 576, 832, 834],
  [33, 321, 561, 576, 833, 833],
  [33, 322, 560, 576, 832, 834],
  [33, 322, 560, 576, 833, 833],
  [34, 320, 560, 576, 832, 835],
  [34, 320, 560, 576, 833, 834],
  [34, 320, 560, 577, 832, 834],
  [34, 320, 560, 577, 833, 833],
  [34, 320, 561, 576, 832, 834]]

theorem all_strict : MostafaFinal.ScoresOn 5 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key90, MostafaFinal.scoresOn_append.mpr
        ⟨key91, MostafaFinal.scoresOn_append.mpr
          ⟨key92, MostafaFinal.scoresOn_append.mpr
            ⟨key93, MostafaFinal.scoresOn_append.mpr
              ⟨key94, MostafaFinal.scoresOn_append.mpr
                ⟨key95, MostafaFinal.scoresOn_append.mpr
                  ⟨key96, MostafaFinal.scoresOn_append.mpr
                    ⟨key97, MostafaFinal.scoresOn_append.mpr
                      ⟨key98, MostafaFinal.scoresOn_append.mpr
                        ⟨key99, MostafaFinal.scoresOn_append.mpr
                          ⟨key100, MostafaFinal.scoresOn_append.mpr
                            ⟨key101, MostafaFinal.scoresOn_append.mpr
                              ⟨key102, MostafaFinal.scoresOn_append.mpr
                                ⟨key103, MostafaFinal.scoresOn_append.mpr
                                  ⟨key104, key105⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit5At90N16
