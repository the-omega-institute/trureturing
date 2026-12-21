/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At186N16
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
namespace Orbit3At186N16

private def code186 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 4, 0, 4].get⟩
private def adj186 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 8, 11], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [3, 10]]
private def witness186 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled186 : Vector Nat 12 := #v[0, 10, 29, 39, 8, 1, 1, 8, 8, 1, 1, 8]
private theorem bfs186 : bfsCheck 12 (adjData adj186) (witnessData witness186) = true := Eq.refl true
private theorem scores186 : scoresCheck 12 1 (witnessData witness186) scaled186.toList = true := Eq.refl true
private theorem margin186 : marginCheck 12 (adjData adj186) scaled186.toList = true := Eq.refl true
private def vertices186 : Vector code186.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code186.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code186.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code186.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code186.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code186.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code186.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code186.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code186.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code186.extra 3))⟩]
private def edges186 : List (code186.Vertex × code186.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code186.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code186.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code186.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code186.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code186.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code186.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code186.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code186.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code186.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code186.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code186.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code186.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code186.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code186.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code186.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code186.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code186.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code186.extra 3))⟩, Sum.inl 2)]
private theorem increasing186 : MostafaCompact.increasing (vertices186.toList.map (vertexKey code186)) = true := Eq.refl true
private theorem verticesChecked186 : (letI := codeOrder code186; vertexVector code186.Vertex) = vertices186 :=
  vertexVector_of_increasing code186 vertices186 increasing186
private theorem edgesChecked186 : ((orderedEdges code186) == edges186) = true := Eq.refl true
private theorem adjRaw186 : ((predecessorsFrom code186 vertices186 edges186).toList == adj186.toList) = true := Eq.refl true
private theorem adjChecked186 : (letI := codeOrder code186; indexedPredecessors code186.graph) = adj186 := by
  rw [← predecessorsFrom_eq, verticesChecked186, beq_iff_eq.mp edgesChecked186]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw186)
private theorem checked186 :
    4 * codeD code186 < (Fintype.card code186.Vertex - 6) * codeC code186 :=
  MostafaFinal.strict_of_compact code186 adj186 witness186 scaled186 1
    adjChecked186.symm bfs186 scores186 margin186

private theorem key186 : MostafaFinal.ScoresOn 3 [[33, 276, 288, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code186 [33, 276, 288, 548] (Eq.refl [33, 276, 288, 548]) (by decide) (by decide +kernel) checked186


private def code187 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 4, 1, 3].get⟩
private def adj187 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 8], [1, 7, 9, 11], [2, 5], [4, 6], [5, 8], [2, 3], [2, 6], [3, 10], [9, 11], [3, 10]]
private def witness187 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (4, 2), (2, 2), (5, 2), (6, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled187 : Vector Nat 12 := #v[0, 20, 58, 73, 16, 2, 2, 60, 16, 9, 1, 9]
private theorem bfs187 : bfsCheck 12 (adjData adj187) (witnessData witness187) = true := Eq.refl true
private theorem scores187 : scoresCheck 12 2 (witnessData witness187) scaled187.toList = true := Eq.refl true
private theorem margin187 : marginCheck 12 (adjData adj187) scaled187.toList = true := Eq.refl true
private def vertices187 : Vector code187.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code187.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code187.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code187.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code187.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code187.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code187.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code187.extra 3))⟩]
private def edges187 : List (code187.Vertex × code187.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code187.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code187.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code187.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code187.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code187.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code187.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code187.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code187.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code187.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code187.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code187.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code187.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code187.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code187.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code187.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inl 2)]
private theorem increasing187 : MostafaCompact.increasing (vertices187.toList.map (vertexKey code187)) = true := Eq.refl true
private theorem verticesChecked187 : (letI := codeOrder code187; vertexVector code187.Vertex) = vertices187 :=
  vertexVector_of_increasing code187 vertices187 increasing187
private theorem edgesChecked187 : ((orderedEdges code187) == edges187) = true := Eq.refl true
private theorem adjRaw187 : ((predecessorsFrom code187 vertices187 edges187).toList == adj187.toList) = true := Eq.refl true
private theorem adjChecked187 : (letI := codeOrder code187; indexedPredecessors code187.graph) = adj187 := by
  rw [← predecessorsFrom_eq, verticesChecked187, beq_iff_eq.mp edgesChecked187]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw187)
private theorem checked187 :
    4 * codeD code187 < (Fintype.card code187.Vertex - 6) * codeC code187 :=
  MostafaFinal.strict_of_compact code187 adj187 witness187 scaled187 2
    adjChecked187.symm bfs187 scores187 margin187

private theorem key187 : MostafaFinal.ScoresOn 3 [[33, 276, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code187 [33, 276, 289, 547] (Eq.refl [33, 276, 289, 547]) (by decide) (by decide +kernel) checked187


private def code188 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 5, 0, 3].get⟩
private def adj188 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 11], [1, 2, 8, 10], [2, 5], [4, 6], [5, 7], [6, 11], [3, 9], [8, 10], [3, 9], [2, 7]]
private def witness188 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]
private def scaled188 : Vector Nat 12 := #v[0, 40, 128, 146, 44, 20, 8, 20, 18, 2, 18, 44]
private theorem bfs188 : bfsCheck 12 (adjData adj188) (witnessData witness188) = true := Eq.refl true
private theorem scores188 : scoresCheck 12 4 (witnessData witness188) scaled188.toList = true := Eq.refl true
private theorem margin188 : marginCheck 12 (adjData adj188) scaled188.toList = true := Eq.refl true
private def vertices188 : Vector code188.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code188.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code188.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code188.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code188.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code188.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code188.extra 1))⟩]
private def edges188 : List (code188.Vertex × code188.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code188.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code188.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code188.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code188.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code188.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code188.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code188.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code188.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code188.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code188.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code188.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code188.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code188.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code188.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code188.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inl 2)]
private theorem increasing188 : MostafaCompact.increasing (vertices188.toList.map (vertexKey code188)) = true := Eq.refl true
private theorem verticesChecked188 : (letI := codeOrder code188; vertexVector code188.Vertex) = vertices188 :=
  vertexVector_of_increasing code188 vertices188 increasing188
private theorem edgesChecked188 : ((orderedEdges code188) == edges188) = true := Eq.refl true
private theorem adjRaw188 : ((predecessorsFrom code188 vertices188 edges188).toList == adj188.toList) = true := Eq.refl true
private theorem adjChecked188 : (letI := codeOrder code188; indexedPredecessors code188.graph) = adj188 := by
  rw [← predecessorsFrom_eq, verticesChecked188, beq_iff_eq.mp edgesChecked188]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw188)
private theorem checked188 :
    4 * codeD code188 < (Fintype.card code188.Vertex - 6) * codeC code188 :=
  MostafaFinal.strict_of_compact code188 adj188 witness188 scaled188 4
    adjChecked188.symm bfs188 scores188 margin188

private theorem key188 : MostafaFinal.ScoresOn 3 [[33, 277, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code188 [33, 277, 288, 547] (Eq.refl [33, 277, 288, 547]) (by decide) (by decide +kernel) checked188


private def code189 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 0, 4].get⟩
private def adj189 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 8, 11], [2, 6], [5, 7], [2, 6], [4, 9], [8, 10], [9, 11], [4, 10]]
private def witness189 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled189 : Vector Nat 12 := #v[0, 20, 49, 36, 82, 9, 1, 9, 16, 2, 2, 16]
private theorem bfs189 : bfsCheck 12 (adjData adj189) (witnessData witness189) = true := Eq.refl true
private theorem scores189 : scoresCheck 12 2 (witnessData witness189) scaled189.toList = true := Eq.refl true
private theorem margin189 : marginCheck 12 (adjData adj189) scaled189.toList = true := Eq.refl true
private def vertices189 : Vector code189.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code189.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code189.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code189.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code189.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code189.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code189.extra 3))⟩]
private def edges189 : List (code189.Vertex × code189.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code189.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code189.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code189.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code189.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code189.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code189.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code189.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code189.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code189.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code189.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inl 2)]
private theorem increasing189 : MostafaCompact.increasing (vertices189.toList.map (vertexKey code189)) = true := Eq.refl true
private theorem verticesChecked189 : (letI := codeOrder code189; vertexVector code189.Vertex) = vertices189 :=
  vertexVector_of_increasing code189 vertices189 increasing189
private theorem edgesChecked189 : ((orderedEdges code189) == edges189) = true := Eq.refl true
private theorem adjRaw189 : ((predecessorsFrom code189 vertices189 edges189).toList == adj189.toList) = true := Eq.refl true
private theorem adjChecked189 : (letI := codeOrder code189; indexedPredecessors code189.graph) = adj189 := by
  rw [← predecessorsFrom_eq, verticesChecked189, beq_iff_eq.mp edgesChecked189]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw189)
private theorem checked189 :
    4 * codeD code189 < (Fintype.card code189.Vertex - 6) * codeC code189 :=
  MostafaFinal.strict_of_compact code189 adj189 witness189 scaled189 2
    adjChecked189.symm bfs189 scores189 margin189

private theorem key189 : MostafaFinal.ScoresOn 3 [[34, 275, 288, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code189 [34, 275, 288, 548] (Eq.refl [34, 275, 288, 548]) (by decide) (by decide +kernel) checked189


private def code190 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 1, 3].get⟩
private def adj190 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 8], [1, 4], [3, 8, 9, 11], [2, 6], [5, 7], [2, 6], [2, 4], [4, 10], [9, 11], [4, 10]]
private def witness190 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled190 : Vector Nat 12 := #v[0, 40, 98, 72, 158, 18, 2, 18, 112, 18, 2, 18]
private theorem bfs190 : bfsCheck 12 (adjData adj190) (witnessData witness190) = true := Eq.refl true
private theorem scores190 : scoresCheck 12 4 (witnessData witness190) scaled190.toList = true := Eq.refl true
private theorem margin190 : marginCheck 12 (adjData adj190) scaled190.toList = true := Eq.refl true
private def vertices190 : Vector code190.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code190.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code190.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code190.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code190.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code190.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code190.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code190.extra 3))⟩]
private def edges190 : List (code190.Vertex × code190.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code190.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code190.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code190.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code190.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code190.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code190.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code190.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code190.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code190.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code190.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code190.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code190.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inl 2)]
private theorem increasing190 : MostafaCompact.increasing (vertices190.toList.map (vertexKey code190)) = true := Eq.refl true
private theorem verticesChecked190 : (letI := codeOrder code190; vertexVector code190.Vertex) = vertices190 :=
  vertexVector_of_increasing code190 vertices190 increasing190
private theorem edgesChecked190 : ((orderedEdges code190) == edges190) = true := Eq.refl true
private theorem adjRaw190 : ((predecessorsFrom code190 vertices190 edges190).toList == adj190.toList) = true := Eq.refl true
private theorem adjChecked190 : (letI := codeOrder code190; indexedPredecessors code190.graph) = adj190 := by
  rw [← predecessorsFrom_eq, verticesChecked190, beq_iff_eq.mp edgesChecked190]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw190)
private theorem checked190 :
    4 * codeD code190 < (Fintype.card code190.Vertex - 6) * codeC code190 :=
  MostafaFinal.strict_of_compact code190 adj190 witness190 scaled190 4
    adjChecked190.symm bfs190 scores190 margin190

private theorem key190 : MostafaFinal.ScoresOn 3 [[34, 275, 289, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code190 [34, 275, 289, 547] (Eq.refl [34, 275, 289, 547]) (by decide) (by decide +kernel) checked190


private def code191 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 4, 0, 3].get⟩
private def adj191 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 8], [1, 4], [2, 3, 9, 11], [2, 6], [5, 7], [6, 8], [2, 7], [4, 10], [9, 11], [4, 10]]
private def witness191 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled191 : Vector Nat 12 := #v[0, 20, 58, 36, 79, 16, 2, 2, 16, 9, 1, 9]
private theorem bfs191 : bfsCheck 12 (adjData adj191) (witnessData witness191) = true := Eq.refl true
private theorem scores191 : scoresCheck 12 2 (witnessData witness191) scaled191.toList = true := Eq.refl true
private theorem margin191 : marginCheck 12 (adjData adj191) scaled191.toList = true := Eq.refl true
private def vertices191 : Vector code191.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code191.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code191.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code191.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code191.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code191.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code191.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code191.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code191.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code191.extra 3))⟩]
private def edges191 : List (code191.Vertex × code191.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code191.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code191.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code191.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code191.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code191.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code191.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code191.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code191.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code191.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code191.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code191.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code191.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code191.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code191.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code191.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code191.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code191.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code191.extra 3))⟩, Sum.inl 2)]
private theorem increasing191 : MostafaCompact.increasing (vertices191.toList.map (vertexKey code191)) = true := Eq.refl true
private theorem verticesChecked191 : (letI := codeOrder code191; vertexVector code191.Vertex) = vertices191 :=
  vertexVector_of_increasing code191 vertices191 increasing191
private theorem edgesChecked191 : ((orderedEdges code191) == edges191) = true := Eq.refl true
private theorem adjRaw191 : ((predecessorsFrom code191 vertices191 edges191).toList == adj191.toList) = true := Eq.refl true
private theorem adjChecked191 : (letI := codeOrder code191; indexedPredecessors code191.graph) = adj191 := by
  rw [← predecessorsFrom_eq, verticesChecked191, beq_iff_eq.mp edgesChecked191]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw191)
private theorem checked191 :
    4 * codeD code191 < (Fintype.card code191.Vertex - 6) * codeC code191 :=
  MostafaFinal.strict_of_compact code191 adj191 witness191 scaled191 2
    adjChecked191.symm bfs191 scores191 margin191

private theorem key191 : MostafaFinal.ScoresOn 3 [[34, 276, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code191 [34, 276, 288, 547] (Eq.refl [34, 276, 288, 547]) (by decide) (by decide +kernel) checked191


private def code192 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[3, 3, 0, 3].get⟩
private def adj192 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 8], [1, 7], [2, 7, 9, 11], [2, 6], [5, 8], [3, 4], [2, 6], [4, 10], [9, 11], [4, 10]]
private def witness192 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 2), (3, 1), (6, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 2), (2, 1), (5, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (1, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (3, 2), (1, 1), (0, 1), (4, 2), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 2), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (5, 4), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled192 : Vector Nat 12 := #v[0, 40, 98, 72, 162, 18, 2, 96, 18, 18, 2, 18]
private theorem bfs192 : bfsCheck 12 (adjData adj192) (witnessData witness192) = true := Eq.refl true
private theorem scores192 : scoresCheck 12 4 (witnessData witness192) scaled192.toList = true := Eq.refl true
private theorem margin192 : marginCheck 12 (adjData adj192) scaled192.toList = true := Eq.refl true
private def vertices192 : Vector code192.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code192.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code192.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code192.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code192.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code192.extra 0))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code192.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code192.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code192.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code192.extra 3))⟩]
private def edges192 : List (code192.Vertex × code192.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code192.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code192.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code192.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code192.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code192.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code192.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code192.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code192.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code192.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code192.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code192.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code192.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code192.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code192.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code192.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code192.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code192.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code192.extra 3))⟩, Sum.inl 2)]
private theorem increasing192 : MostafaCompact.increasing (vertices192.toList.map (vertexKey code192)) = true := Eq.refl true
private theorem verticesChecked192 : (letI := codeOrder code192; vertexVector code192.Vertex) = vertices192 :=
  vertexVector_of_increasing code192 vertices192 increasing192
private theorem edgesChecked192 : ((orderedEdges code192) == edges192) = true := Eq.refl true
private theorem adjRaw192 : ((predecessorsFrom code192 vertices192 edges192).toList == adj192.toList) = true := Eq.refl true
private theorem adjChecked192 : (letI := codeOrder code192; indexedPredecessors code192.graph) = adj192 := by
  rw [← predecessorsFrom_eq, verticesChecked192, beq_iff_eq.mp edgesChecked192]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw192)
private theorem checked192 :
    4 * codeD code192 < (Fintype.card code192.Vertex - 6) * codeC code192 :=
  MostafaFinal.strict_of_compact code192 adj192 witness192 scaled192 4
    adjChecked192.symm bfs192 scores192 margin192

private theorem key192 : MostafaFinal.ScoresOn 3 [[35, 275, 288, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code192 [35, 275, 288, 547] (Eq.refl [35, 275, 288, 547]) (by decide) (by decide +kernel) checked192


private def code193 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 0, 7].get⟩
private def adj193 : Vector (List (Fin 13)) 13 := #v[[2], [2, 3, 5], [0, 1, 6, 12], [1, 4], [3, 5], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness193 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2)], #v[(3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (5, 2), (4, 2), (6, 2), (7, 4), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled193 : Vector Nat 13 := #v[0, 110, 174, 20, 2, 20, 68, 48, 28, 18, 28, 48, 68]
private theorem bfs193 : bfsCheck 13 (adjData adj193) (witnessData witness193) = true := Eq.refl true
private theorem scores193 : scoresCheck 13 4 (witnessData witness193) scaled193.toList = true := Eq.refl true
private theorem margin193 : marginCheck 13 (adjData adj193) scaled193.toList = true := Eq.refl true
private def vertices193 : Vector code193.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code193.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code193.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code193.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code193.extra 3))⟩]
private def edges193 : List (code193.Vertex × code193.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code193.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code193.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code193.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code193.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code193.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code193.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code193.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code193.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code193.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code193.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code193.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code193.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code193.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inl 2)]
private theorem increasing193 : MostafaCompact.increasing (vertices193.toList.map (vertexKey code193)) = true := Eq.refl true
private theorem verticesChecked193 : (letI := codeOrder code193; vertexVector code193.Vertex) = vertices193 :=
  vertexVector_of_increasing code193 vertices193 increasing193
private theorem edgesChecked193 : ((orderedEdges code193) == edges193) = true := Eq.refl true
private theorem adjRaw193 : ((predecessorsFrom code193 vertices193 edges193).toList == adj193.toList) = true := Eq.refl true
private theorem adjChecked193 : (letI := codeOrder code193; indexedPredecessors code193.graph) = adj193 := by
  rw [← predecessorsFrom_eq, verticesChecked193, beq_iff_eq.mp edgesChecked193]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw193)
private theorem checked193 :
    4 * codeD code193 < (Fintype.card code193.Vertex - 6) * codeC code193 :=
  MostafaFinal.strict_of_compact code193 adj193 witness193 scaled193 4
    adjChecked193.symm bfs193 scores193 margin193

private theorem key193 : MostafaFinal.ScoresOn 3 [[32, 275, 288, 551]] :=
  MostafaFinal.scoresOn_singleton_of_serial code193 [32, 275, 288, 551] (Eq.refl [32, 275, 288, 551]) (by decide) (by decide +kernel) checked193


private def code194 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 1, 6].get⟩
private def adj194 : Vector (List (Fin 13)) 13 := #v[[2], [3, 5, 6], [0, 6, 7, 12], [1, 4], [3, 5], [1, 4], [1, 2], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness194 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled194 : Vector Nat 13 := #v[0, 55, 88, 10, 1, 10, 64, 30, 18, 6, 6, 18, 30]
private theorem bfs194 : bfsCheck 13 (adjData adj194) (witnessData witness194) = true := Eq.refl true
private theorem scores194 : scoresCheck 13 2 (witnessData witness194) scaled194.toList = true := Eq.refl true
private theorem margin194 : marginCheck 13 (adjData adj194) scaled194.toList = true := Eq.refl true
private def vertices194 : Vector code194.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code194.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code194.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code194.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code194.extra 3))⟩]
private def edges194 : List (code194.Vertex × code194.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code194.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code194.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code194.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code194.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code194.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code194.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code194.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inl 2)]
private theorem increasing194 : MostafaCompact.increasing (vertices194.toList.map (vertexKey code194)) = true := Eq.refl true
private theorem verticesChecked194 : (letI := codeOrder code194; vertexVector code194.Vertex) = vertices194 :=
  vertexVector_of_increasing code194 vertices194 increasing194
private theorem edgesChecked194 : ((orderedEdges code194) == edges194) = true := Eq.refl true
private theorem adjRaw194 : ((predecessorsFrom code194 vertices194 edges194).toList == adj194.toList) = true := Eq.refl true
private theorem adjChecked194 : (letI := codeOrder code194; indexedPredecessors code194.graph) = adj194 := by
  rw [← predecessorsFrom_eq, verticesChecked194, beq_iff_eq.mp edgesChecked194]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw194)
private theorem checked194 :
    4 * codeD code194 < (Fintype.card code194.Vertex - 6) * codeC code194 :=
  MostafaFinal.strict_of_compact code194 adj194 witness194 scaled194 2
    adjChecked194.symm bfs194 scores194 margin194

private theorem key194 : MostafaFinal.ScoresOn 3 [[32, 275, 289, 550]] :=
  MostafaFinal.scoresOn_singleton_of_serial code194 [32, 275, 289, 550] (Eq.refl [32, 275, 289, 550]) (by decide) (by decide +kernel) checked194


private def code195 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 2, 5].get⟩
private def adj195 : Vector (List (Fin 13)) 13 := #v[[2], [3, 5, 6], [0, 7, 8, 12], [1, 4], [3, 5], [1, 4], [1, 7], [2, 6], [2, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness195 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (6, 2), (3, 2), (7, 2), (8, 4), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled195 : Vector Nat 13 := #v[0, 110, 172, 20, 2, 20, 128, 140, 50, 22, 8, 22, 50]
private theorem bfs195 : bfsCheck 13 (adjData adj195) (witnessData witness195) = true := Eq.refl true
private theorem scores195 : scoresCheck 13 4 (witnessData witness195) scaled195.toList = true := Eq.refl true
private theorem margin195 : marginCheck 13 (adjData adj195) scaled195.toList = true := Eq.refl true
private def vertices195 : Vector code195.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code195.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code195.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code195.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code195.extra 3))⟩]
private def edges195 : List (code195.Vertex × code195.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code195.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code195.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code195.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code195.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code195.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code195.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code195.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code195.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inl 2)]
private theorem increasing195 : MostafaCompact.increasing (vertices195.toList.map (vertexKey code195)) = true := Eq.refl true
private theorem verticesChecked195 : (letI := codeOrder code195; vertexVector code195.Vertex) = vertices195 :=
  vertexVector_of_increasing code195 vertices195 increasing195
private theorem edgesChecked195 : ((orderedEdges code195) == edges195) = true := Eq.refl true
private theorem adjRaw195 : ((predecessorsFrom code195 vertices195 edges195).toList == adj195.toList) = true := Eq.refl true
private theorem adjChecked195 : (letI := codeOrder code195; indexedPredecessors code195.graph) = adj195 := by
  rw [← predecessorsFrom_eq, verticesChecked195, beq_iff_eq.mp edgesChecked195]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw195)
private theorem checked195 :
    4 * codeD code195 < (Fintype.card code195.Vertex - 6) * codeC code195 :=
  MostafaFinal.strict_of_compact code195 adj195 witness195 scaled195 4
    adjChecked195.symm bfs195 scores195 margin195

private theorem key195 : MostafaFinal.ScoresOn 3 [[32, 275, 290, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code195 [32, 275, 290, 549] (Eq.refl [32, 275, 290, 549]) (by decide) (by decide +kernel) checked195


private def code196 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 3, 4].get⟩
private def adj196 : Vector (List (Fin 13)) 13 := #v[[2], [3, 5, 6], [0, 8, 9, 12], [1, 4], [3, 5], [1, 4], [1, 7], [6, 8], [2, 7], [2, 10], [9, 11], [10, 12], [2, 11]]
private def witness196 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 2), (2, 2), (6, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(6, 1), (1, 1), (5, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (6, 1), (2, 1), (7, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (6, 1), (2, 1), (7, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled196 : Vector Nat 13 := #v[0, 55, 80, 10, 1, 10, 64, 70, 72, 18, 2, 2, 18]
private theorem bfs196 : bfsCheck 13 (adjData adj196) (witnessData witness196) = true := Eq.refl true
private theorem scores196 : scoresCheck 13 2 (witnessData witness196) scaled196.toList = true := Eq.refl true
private theorem margin196 : marginCheck 13 (adjData adj196) scaled196.toList = true := Eq.refl true
private def vertices196 : Vector code196.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code196.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code196.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code196.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code196.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code196.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code196.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code196.extra 3))⟩]
private def edges196 : List (code196.Vertex × code196.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code196.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code196.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code196.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code196.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code196.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code196.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code196.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code196.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code196.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code196.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code196.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code196.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code196.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code196.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code196.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code196.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code196.extra 3))⟩, Sum.inl 2)]
private theorem increasing196 : MostafaCompact.increasing (vertices196.toList.map (vertexKey code196)) = true := Eq.refl true
private theorem verticesChecked196 : (letI := codeOrder code196; vertexVector code196.Vertex) = vertices196 :=
  vertexVector_of_increasing code196 vertices196 increasing196
private theorem edgesChecked196 : ((orderedEdges code196) == edges196) = true := Eq.refl true
private theorem adjRaw196 : ((predecessorsFrom code196 vertices196 edges196).toList == adj196.toList) = true := Eq.refl true
private theorem adjChecked196 : (letI := codeOrder code196; indexedPredecessors code196.graph) = adj196 := by
  rw [← predecessorsFrom_eq, verticesChecked196, beq_iff_eq.mp edgesChecked196]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw196)
private theorem checked196 :
    4 * codeD code196 < (Fintype.card code196.Vertex - 6) * codeC code196 :=
  MostafaFinal.strict_of_compact code196 adj196 witness196 scaled196 2
    adjChecked196.symm bfs196 scores196 margin196

private theorem key196 : MostafaFinal.ScoresOn 3 [[32, 275, 291, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code196 [32, 275, 291, 548] (Eq.refl [32, 275, 291, 548]) (by decide) (by decide +kernel) checked196


private def code197 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 4, 3].get⟩
private def adj197 : Vector (List (Fin 13)) 13 := #v[[2], [3, 5, 6], [0, 9, 10, 12], [1, 4], [3, 5], [1, 4], [1, 7], [6, 8], [7, 9], [2, 8], [2, 11], [10, 12], [2, 11]]
private def witness197 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (6, 1), (1, 1), (7, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (5, 1), (0, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 2), (2, 2), (7, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(7, 1), (1, 1), (6, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (6, 1), (1, 1), (7, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (7, 2), (2, 2), (8, 2), (9, 4), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (6, 1), (1, 1), (7, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled197 : Vector Nat 13 := #v[0, 110, 142, 20, 2, 20, 128, 140, 144, 140, 20, 2, 20]
private theorem bfs197 : bfsCheck 13 (adjData adj197) (witnessData witness197) = true := Eq.refl true
private theorem scores197 : scoresCheck 13 4 (witnessData witness197) scaled197.toList = true := Eq.refl true
private theorem margin197 : marginCheck 13 (adjData adj197) scaled197.toList = true := Eq.refl true
private def vertices197 : Vector code197.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code197.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code197.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code197.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code197.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code197.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code197.extra 3))⟩]
private def edges197 : List (code197.Vertex × code197.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code197.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code197.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code197.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code197.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code197.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code197.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code197.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code197.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code197.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code197.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code197.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code197.extra 3))⟩, Sum.inl 2)]
private theorem increasing197 : MostafaCompact.increasing (vertices197.toList.map (vertexKey code197)) = true := Eq.refl true
private theorem verticesChecked197 : (letI := codeOrder code197; vertexVector code197.Vertex) = vertices197 :=
  vertexVector_of_increasing code197 vertices197 increasing197
private theorem edgesChecked197 : ((orderedEdges code197) == edges197) = true := Eq.refl true
private theorem adjRaw197 : ((predecessorsFrom code197 vertices197 edges197).toList == adj197.toList) = true := Eq.refl true
private theorem adjChecked197 : (letI := codeOrder code197; indexedPredecessors code197.graph) = adj197 := by
  rw [← predecessorsFrom_eq, verticesChecked197, beq_iff_eq.mp edgesChecked197]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw197)
private theorem checked197 :
    4 * codeD code197 < (Fintype.card code197.Vertex - 6) * codeC code197 :=
  MostafaFinal.strict_of_compact code197 adj197 witness197 scaled197 4
    adjChecked197.symm bfs197 scores197 margin197

private theorem key197 : MostafaFinal.ScoresOn 3 [[32, 275, 292, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code197 [32, 275, 292, 547] (Eq.refl [32, 275, 292, 547]) (by decide) (by decide +kernel) checked197


private def code198 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 0, 6].get⟩
private def adj198 : Vector (List (Fin 13)) 13 := #v[[2], [2, 3, 6], [0, 1, 7, 12], [1, 4], [3, 5], [4, 6], [1, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness198 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled198 : Vector Nat 13 := #v[0, 33, 44, 9, 1, 1, 9, 15, 9, 3, 3, 9, 15]
private theorem bfs198 : bfsCheck 13 (adjData adj198) (witnessData witness198) = true := Eq.refl true
private theorem scores198 : scoresCheck 13 1 (witnessData witness198) scaled198.toList = true := Eq.refl true
private theorem margin198 : marginCheck 13 (adjData adj198) scaled198.toList = true := Eq.refl true
private def vertices198 : Vector code198.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code198.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code198.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code198.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code198.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code198.extra 3))⟩]
private def edges198 : List (code198.Vertex × code198.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code198.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code198.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code198.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code198.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code198.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code198.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code198.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code198.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code198.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code198.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code198.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code198.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code198.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code198.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inl 2)]
private theorem increasing198 : MostafaCompact.increasing (vertices198.toList.map (vertexKey code198)) = true := Eq.refl true
private theorem verticesChecked198 : (letI := codeOrder code198; vertexVector code198.Vertex) = vertices198 :=
  vertexVector_of_increasing code198 vertices198 increasing198
private theorem edgesChecked198 : ((orderedEdges code198) == edges198) = true := Eq.refl true
private theorem adjRaw198 : ((predecessorsFrom code198 vertices198 edges198).toList == adj198.toList) = true := Eq.refl true
private theorem adjChecked198 : (letI := codeOrder code198; indexedPredecessors code198.graph) = adj198 := by
  rw [← predecessorsFrom_eq, verticesChecked198, beq_iff_eq.mp edgesChecked198]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw198)
private theorem checked198 :
    4 * codeD code198 < (Fintype.card code198.Vertex - 6) * codeC code198 :=
  MostafaFinal.strict_of_compact code198 adj198 witness198 scaled198 1
    adjChecked198.symm bfs198 scores198 margin198

private theorem key198 : MostafaFinal.ScoresOn 3 [[32, 276, 288, 550]] :=
  MostafaFinal.scoresOn_singleton_of_serial code198 [32, 276, 288, 550] (Eq.refl [32, 276, 288, 550]) (by decide) (by decide +kernel) checked198


private def code199 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 1, 5].get⟩
private def adj199 : Vector (List (Fin 13)) 13 := #v[[2], [3, 6, 7], [0, 6, 8, 12], [1, 4], [3, 5], [4, 7], [1, 2], [1, 5], [2, 9], [8, 10], [9, 11], [10, 12], [2, 11]]
private def witness199 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (5, 2), (3, 2), (6, 2), (7, 2), (7, 2), (4, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled199 : Vector Nat 13 := #v[0, 66, 86, 18, 2, 2, 70, 18, 25, 11, 4, 11, 25]
private theorem bfs199 : bfsCheck 13 (adjData adj199) (witnessData witness199) = true := Eq.refl true
private theorem scores199 : scoresCheck 13 2 (witnessData witness199) scaled199.toList = true := Eq.refl true
private theorem margin199 : marginCheck 13 (adjData adj199) scaled199.toList = true := Eq.refl true
private def vertices199 : Vector code199.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code199.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code199.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code199.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code199.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code199.extra 3))⟩]
private def edges199 : List (code199.Vertex × code199.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code199.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code199.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code199.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code199.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code199.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code199.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code199.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code199.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code199.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code199.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code199.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code199.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code199.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code199.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inl 2)]
private theorem increasing199 : MostafaCompact.increasing (vertices199.toList.map (vertexKey code199)) = true := Eq.refl true
private theorem verticesChecked199 : (letI := codeOrder code199; vertexVector code199.Vertex) = vertices199 :=
  vertexVector_of_increasing code199 vertices199 increasing199
private theorem edgesChecked199 : ((orderedEdges code199) == edges199) = true := Eq.refl true
private theorem adjRaw199 : ((predecessorsFrom code199 vertices199 edges199).toList == adj199.toList) = true := Eq.refl true
private theorem adjChecked199 : (letI := codeOrder code199; indexedPredecessors code199.graph) = adj199 := by
  rw [← predecessorsFrom_eq, verticesChecked199, beq_iff_eq.mp edgesChecked199]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw199)
private theorem checked199 :
    4 * codeD code199 < (Fintype.card code199.Vertex - 6) * codeC code199 :=
  MostafaFinal.strict_of_compact code199 adj199 witness199 scaled199 2
    adjChecked199.symm bfs199 scores199 margin199

private theorem key199 : MostafaFinal.ScoresOn 3 [[32, 276, 289, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code199 [32, 276, 289, 549] (Eq.refl [32, 276, 289, 549]) (by decide) (by decide +kernel) checked199


private def code200 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 2, 4].get⟩
private def adj200 : Vector (List (Fin 13)) 13 := #v[[2], [3, 6, 8], [0, 7, 9, 12], [1, 4], [3, 5], [4, 8], [1, 7], [2, 6], [1, 5], [2, 10], [9, 11], [10, 12], [2, 11]]
private def witness200 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (6, 1), (7, 1), (7, 1), (4, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (6, 1), (7, 1), (7, 1), (4, 1), (3, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled200 : Vector Nat 13 := #v[0, 33, 40, 9, 1, 1, 35, 36, 9, 9, 1, 1, 9]
private theorem bfs200 : bfsCheck 13 (adjData adj200) (witnessData witness200) = true := Eq.refl true
private theorem scores200 : scoresCheck 13 1 (witnessData witness200) scaled200.toList = true := Eq.refl true
private theorem margin200 : marginCheck 13 (adjData adj200) scaled200.toList = true := Eq.refl true
private def vertices200 : Vector code200.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code200.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code200.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code200.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code200.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code200.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code200.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code200.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code200.extra 3))⟩]
private def edges200 : List (code200.Vertex × code200.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code200.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code200.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code200.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code200.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code200.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code200.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code200.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code200.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code200.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code200.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code200.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code200.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code200.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code200.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code200.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code200.extra 3))⟩, Sum.inl 2)]
private theorem increasing200 : MostafaCompact.increasing (vertices200.toList.map (vertexKey code200)) = true := Eq.refl true
private theorem verticesChecked200 : (letI := codeOrder code200; vertexVector code200.Vertex) = vertices200 :=
  vertexVector_of_increasing code200 vertices200 increasing200
private theorem edgesChecked200 : ((orderedEdges code200) == edges200) = true := Eq.refl true
private theorem adjRaw200 : ((predecessorsFrom code200 vertices200 edges200).toList == adj200.toList) = true := Eq.refl true
private theorem adjChecked200 : (letI := codeOrder code200; indexedPredecessors code200.graph) = adj200 := by
  rw [← predecessorsFrom_eq, verticesChecked200, beq_iff_eq.mp edgesChecked200]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw200)
private theorem checked200 :
    4 * codeD code200 < (Fintype.card code200.Vertex - 6) * codeC code200 :=
  MostafaFinal.strict_of_compact code200 adj200 witness200 scaled200 1
    adjChecked200.symm bfs200 scores200 margin200

private theorem key200 : MostafaFinal.ScoresOn 3 [[32, 276, 290, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code200 [32, 276, 290, 548] (Eq.refl [32, 276, 290, 548]) (by decide) (by decide +kernel) checked200


private def code201 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 3, 3].get⟩
private def adj201 : Vector (List (Fin 13)) 13 := #v[[2], [3, 6, 9], [0, 8, 10, 12], [1, 4], [3, 5], [4, 9], [1, 7], [6, 8], [2, 7], [1, 5], [2, 11], [10, 12], [2, 11]]
private def witness201 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (7, 1), (4, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (5, 1), (1, 1), (6, 1), (7, 1), (7, 1), (4, 1), (3, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (6, 2), (2, 2), (7, 2), (8, 2), (8, 2), (5, 2), (4, 2), (3, 2), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (6, 1), (7, 1), (7, 1), (4, 1), (3, 1), (2, 1), (6, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled201 : Vector Nat 13 := #v[0, 66, 71, 18, 2, 2, 70, 72, 70, 18, 10, 1, 10]
private theorem bfs201 : bfsCheck 13 (adjData adj201) (witnessData witness201) = true := Eq.refl true
private theorem scores201 : scoresCheck 13 2 (witnessData witness201) scaled201.toList = true := Eq.refl true
private theorem margin201 : marginCheck 13 (adjData adj201) scaled201.toList = true := Eq.refl true
private def vertices201 : Vector code201.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code201.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code201.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code201.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code201.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code201.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code201.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code201.extra 3))⟩]
private def edges201 : List (code201.Vertex × code201.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code201.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code201.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code201.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code201.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code201.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code201.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code201.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code201.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code201.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code201.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code201.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code201.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code201.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code201.extra 3))⟩, Sum.inl 2)]
private theorem increasing201 : MostafaCompact.increasing (vertices201.toList.map (vertexKey code201)) = true := Eq.refl true
private theorem verticesChecked201 : (letI := codeOrder code201; vertexVector code201.Vertex) = vertices201 :=
  vertexVector_of_increasing code201 vertices201 increasing201
private theorem edgesChecked201 : ((orderedEdges code201) == edges201) = true := Eq.refl true
private theorem adjRaw201 : ((predecessorsFrom code201 vertices201 edges201).toList == adj201.toList) = true := Eq.refl true
private theorem adjChecked201 : (letI := codeOrder code201; indexedPredecessors code201.graph) = adj201 := by
  rw [← predecessorsFrom_eq, verticesChecked201, beq_iff_eq.mp edgesChecked201]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw201)
private theorem checked201 :
    4 * codeD code201 < (Fintype.card code201.Vertex - 6) * codeC code201 :=
  MostafaFinal.strict_of_compact code201 adj201 witness201 scaled201 2
    adjChecked201.symm bfs201 scores201 margin201

private theorem key201 : MostafaFinal.ScoresOn 3 [[32, 276, 291, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code201 [32, 276, 291, 547] (Eq.refl [32, 276, 291, 547]) (by decide) (by decide +kernel) checked201

def keys : List (List ℕ) := [[33, 276, 288, 548],
  [33, 276, 289, 547],
  [33, 277, 288, 547],
  [34, 275, 288, 548],
  [34, 275, 289, 547],
  [34, 276, 288, 547],
  [35, 275, 288, 547],
  [32, 275, 288, 551],
  [32, 275, 289, 550],
  [32, 275, 290, 549],
  [32, 275, 291, 548],
  [32, 275, 292, 547],
  [32, 276, 288, 550],
  [32, 276, 289, 549],
  [32, 276, 290, 548],
  [32, 276, 291, 547]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key186, MostafaFinal.scoresOn_append.mpr
        ⟨key187, MostafaFinal.scoresOn_append.mpr
          ⟨key188, MostafaFinal.scoresOn_append.mpr
            ⟨key189, MostafaFinal.scoresOn_append.mpr
              ⟨key190, MostafaFinal.scoresOn_append.mpr
                ⟨key191, MostafaFinal.scoresOn_append.mpr
                  ⟨key192, MostafaFinal.scoresOn_append.mpr
                    ⟨key193, MostafaFinal.scoresOn_append.mpr
                      ⟨key194, MostafaFinal.scoresOn_append.mpr
                        ⟨key195, MostafaFinal.scoresOn_append.mpr
                          ⟨key196, MostafaFinal.scoresOn_append.mpr
                            ⟨key197, MostafaFinal.scoresOn_append.mpr
                              ⟨key198, MostafaFinal.scoresOn_append.mpr
                                ⟨key199, MostafaFinal.scoresOn_append.mpr
                                  ⟨key200, key201⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At186N16
