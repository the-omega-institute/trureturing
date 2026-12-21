/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At58N16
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
namespace Orbit3At58N16

private def code58 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 5, 4].get⟩
private def adj58 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 7, 10, 11], [1, 4], [3, 5], [4, 6], [5, 11], [2, 8], [7, 9], [8, 10], [2, 9], [2, 6]]
private def witness58 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]
private def scaled58 : Vector Nat 12 := #v[0, 21, 34, 9, 4, 3, 7, 8, 1, 1, 8, 12]
private theorem bfs58 : bfsCheck 12 (adjData adj58) (witnessData witness58) = true := Eq.refl true
private theorem scores58 : scoresCheck 12 1 (witnessData witness58) scaled58.toList = true := Eq.refl true
private theorem margin58 : marginCheck 12 (adjData adj58) scaled58.toList = true := Eq.refl true
private def vertices58 : Vector code58.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code58.extra 2))⟩]
private def edges58 : List (code58.Vertex × code58.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inl 2)]
private theorem increasing58 : MostafaCompact.increasing (vertices58.toList.map (vertexKey code58)) = true := Eq.refl true
private theorem verticesChecked58 : (letI := codeOrder code58; vertexVector code58.Vertex) = vertices58 :=
  vertexVector_of_increasing code58 vertices58 increasing58
private theorem edgesChecked58 : ((orderedEdges code58) == edges58) = true := Eq.refl true
private theorem adjRaw58 : ((predecessorsFrom code58 vertices58 edges58).toList == adj58.toList) = true := Eq.refl true
private theorem adjChecked58 : (letI := codeOrder code58; indexedPredecessors code58.graph) = adj58 := by
  rw [← predecessorsFrom_eq, verticesChecked58, beq_iff_eq.mp edgesChecked58]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw58)
private theorem checked58 :
    4 * codeD code58 < (Fintype.card code58.Vertex - 6) * codeC code58 :=
  MostafaFinal.strict_of_compact code58 adj58 witness58 scaled58 1
    adjChecked58.symm bfs58 scores58 margin58

private theorem key58 : MostafaFinal.ScoresOn 3 [[16, 288, 293, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code58 [16, 288, 293, 548] (Eq.refl [16, 288, 293, 548]) (by decide) (by decide +kernel) checked58


private def code59 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 6, 3].get⟩
private def adj59 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 7, 9, 11], [1, 4], [3, 5], [4, 6], [5, 10], [2, 8], [7, 9], [2, 8], [6, 11], [2, 10]]
private def witness59 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 2), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled59 : Vector Nat 12 := #v[0, 88, 126, 46, 30, 20, 24, 18, 2, 18, 38, 54]
private theorem bfs59 : bfsCheck 12 (adjData adj59) (witnessData witness59) = true := Eq.refl true
private theorem scores59 : scoresCheck 12 4 (witnessData witness59) scaled59.toList = true := Eq.refl true
private theorem margin59 : marginCheck 12 (adjData adj59) scaled59.toList = true := Eq.refl true
private def vertices59 : Vector code59.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code59.extra 2))⟩]
private def edges59 : List (code59.Vertex × code59.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code59.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code59.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inl 2)]
private theorem increasing59 : MostafaCompact.increasing (vertices59.toList.map (vertexKey code59)) = true := Eq.refl true
private theorem verticesChecked59 : (letI := codeOrder code59; vertexVector code59.Vertex) = vertices59 :=
  vertexVector_of_increasing code59 vertices59 increasing59
private theorem edgesChecked59 : ((orderedEdges code59) == edges59) = true := Eq.refl true
private theorem adjRaw59 : ((predecessorsFrom code59 vertices59 edges59).toList == adj59.toList) = true := Eq.refl true
private theorem adjChecked59 : (letI := codeOrder code59; indexedPredecessors code59.graph) = adj59 := by
  rw [← predecessorsFrom_eq, verticesChecked59, beq_iff_eq.mp edgesChecked59]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw59)
private theorem checked59 :
    4 * codeD code59 < (Fintype.card code59.Vertex - 6) * codeC code59 :=
  MostafaFinal.strict_of_compact code59 adj59 witness59 scaled59 4
    adjChecked59.symm bfs59 scores59 margin59

private theorem key59 : MostafaFinal.ScoresOn 3 [[16, 288, 294, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code59 [16, 288, 294, 547] (Eq.refl [16, 288, 294, 547]) (by decide) (by decide +kernel) checked59


private def code60 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 1, 7].get⟩
private def adj60 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 4], [3, 4, 5, 11], [1, 2], [1, 2], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness60 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2), (3, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 4), (6, 4), (4, 2), (5, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled60 : Vector Nat 12 := #v[0, 42, 132, 32, 32, 58, 42, 26, 18, 26, 42, 58]
private theorem bfs60 : bfsCheck 12 (adjData adj60) (witnessData witness60) = true := Eq.refl true
private theorem scores60 : scoresCheck 12 4 (witnessData witness60) scaled60.toList = true := Eq.refl true
private theorem margin60 : marginCheck 12 (adjData adj60) scaled60.toList = true := Eq.refl true
private def vertices60 : Vector code60.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code60.extra 3))⟩]
private def edges60 : List (code60.Vertex × code60.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inl 2)]
private theorem increasing60 : MostafaCompact.increasing (vertices60.toList.map (vertexKey code60)) = true := Eq.refl true
private theorem verticesChecked60 : (letI := codeOrder code60; vertexVector code60.Vertex) = vertices60 :=
  vertexVector_of_increasing code60 vertices60 increasing60
private theorem edgesChecked60 : ((orderedEdges code60) == edges60) = true := Eq.refl true
private theorem adjRaw60 : ((predecessorsFrom code60 vertices60 edges60).toList == adj60.toList) = true := Eq.refl true
private theorem adjChecked60 : (letI := codeOrder code60; indexedPredecessors code60.graph) = adj60 := by
  rw [← predecessorsFrom_eq, verticesChecked60, beq_iff_eq.mp edgesChecked60]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw60)
private theorem checked60 :
    4 * codeD code60 < (Fintype.card code60.Vertex - 6) * codeC code60 :=
  MostafaFinal.strict_of_compact code60 adj60 witness60 scaled60 4
    adjChecked60.symm bfs60 scores60 margin60

private theorem key60 : MostafaFinal.ScoresOn 3 [[16, 289, 289, 551]] :=
  MostafaFinal.scoresOn_singleton_of_serial code60 [16, 289, 289, 551] (Eq.refl [16, 289, 289, 551]) (by decide) (by decide +kernel) checked60


private def code61 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 2, 6].get⟩
private def adj61 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 4], [3, 5, 6, 11], [1, 2], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness61 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled61 : Vector Nat 12 := #v[0, 11, 34, 14, 2, 7, 13, 8, 3, 3, 8, 13]
private theorem bfs61 : bfsCheck 12 (adjData adj61) (witnessData witness61) = true := Eq.refl true
private theorem scores61 : scoresCheck 12 1 (witnessData witness61) scaled61.toList = true := Eq.refl true
private theorem margin61 : marginCheck 12 (adjData adj61) scaled61.toList = true := Eq.refl true
private def vertices61 : Vector code61.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code61.extra 3))⟩]
private def edges61 : List (code61.Vertex × code61.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code61.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inl 2)]
private theorem increasing61 : MostafaCompact.increasing (vertices61.toList.map (vertexKey code61)) = true := Eq.refl true
private theorem verticesChecked61 : (letI := codeOrder code61; vertexVector code61.Vertex) = vertices61 :=
  vertexVector_of_increasing code61 vertices61 increasing61
private theorem edgesChecked61 : ((orderedEdges code61) == edges61) = true := Eq.refl true
private theorem adjRaw61 : ((predecessorsFrom code61 vertices61 edges61).toList == adj61.toList) = true := Eq.refl true
private theorem adjChecked61 : (letI := codeOrder code61; indexedPredecessors code61.graph) = adj61 := by
  rw [← predecessorsFrom_eq, verticesChecked61, beq_iff_eq.mp edgesChecked61]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw61)
private theorem checked61 :
    4 * codeD code61 < (Fintype.card code61.Vertex - 6) * codeC code61 :=
  MostafaFinal.strict_of_compact code61 adj61 witness61 scaled61 1
    adjChecked61.symm bfs61 scores61 margin61

private theorem key61 : MostafaFinal.ScoresOn 3 [[16, 289, 290, 550]] :=
  MostafaFinal.scoresOn_singleton_of_serial code61 [16, 289, 290, 550] (Eq.refl [16, 289, 290, 550]) (by decide) (by decide +kernel) checked61


private def code62 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 3, 5].get⟩
private def adj62 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 4], [3, 6, 7, 11], [1, 2], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness62 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (6, 4), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled62 : Vector Nat 12 := #v[0, 58, 138, 64, 14, 20, 38, 44, 20, 8, 20, 44]
private theorem bfs62 : bfsCheck 12 (adjData adj62) (witnessData witness62) = true := Eq.refl true
private theorem scores62 : scoresCheck 12 4 (witnessData witness62) scaled62.toList = true := Eq.refl true
private theorem margin62 : marginCheck 12 (adjData adj62) scaled62.toList = true := Eq.refl true
private def vertices62 : Vector code62.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code62.extra 3))⟩]
private def edges62 : List (code62.Vertex × code62.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code62.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code62.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inl 2)]
private theorem increasing62 : MostafaCompact.increasing (vertices62.toList.map (vertexKey code62)) = true := Eq.refl true
private theorem verticesChecked62 : (letI := codeOrder code62; vertexVector code62.Vertex) = vertices62 :=
  vertexVector_of_increasing code62 vertices62 increasing62
private theorem edgesChecked62 : ((orderedEdges code62) == edges62) = true := Eq.refl true
private theorem adjRaw62 : ((predecessorsFrom code62 vertices62 edges62).toList == adj62.toList) = true := Eq.refl true
private theorem adjChecked62 : (letI := codeOrder code62; indexedPredecessors code62.graph) = adj62 := by
  rw [← predecessorsFrom_eq, verticesChecked62, beq_iff_eq.mp edgesChecked62]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw62)
private theorem checked62 :
    4 * codeD code62 < (Fintype.card code62.Vertex - 6) * codeC code62 :=
  MostafaFinal.strict_of_compact code62 adj62 witness62 scaled62 4
    adjChecked62.symm bfs62 scores62 margin62

private theorem key62 : MostafaFinal.ScoresOn 3 [[16, 289, 291, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code62 [16, 289, 291, 549] (Eq.refl [16, 289, 291, 549]) (by decide) (by decide +kernel) checked62


private def code63 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 4, 4].get⟩
private def adj63 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 4], [3, 7, 8, 11], [1, 2], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [8, 10], [9, 11], [2, 10]]
private def witness63 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled63 : Vector Nat 12 := #v[0, 17, 33, 17, 5, 4, 7, 11, 8, 1, 1, 8]
private theorem bfs63 : bfsCheck 12 (adjData adj63) (witnessData witness63) = true := Eq.refl true
private theorem scores63 : scoresCheck 12 1 (witnessData witness63) scaled63.toList = true := Eq.refl true
private theorem margin63 : marginCheck 12 (adjData adj63) scaled63.toList = true := Eq.refl true
private def vertices63 : Vector code63.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code63.extra 3))⟩]
private def edges63 : List (code63.Vertex × code63.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code63.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code63.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code63.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inl 2)]
private theorem increasing63 : MostafaCompact.increasing (vertices63.toList.map (vertexKey code63)) = true := Eq.refl true
private theorem verticesChecked63 : (letI := codeOrder code63; vertexVector code63.Vertex) = vertices63 :=
  vertexVector_of_increasing code63 vertices63 increasing63
private theorem edgesChecked63 : ((orderedEdges code63) == edges63) = true := Eq.refl true
private theorem adjRaw63 : ((predecessorsFrom code63 vertices63 edges63).toList == adj63.toList) = true := Eq.refl true
private theorem adjChecked63 : (letI := codeOrder code63; indexedPredecessors code63.graph) = adj63 := by
  rw [← predecessorsFrom_eq, verticesChecked63, beq_iff_eq.mp edgesChecked63]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw63)
private theorem checked63 :
    4 * codeD code63 < (Fintype.card code63.Vertex - 6) * codeC code63 :=
  MostafaFinal.strict_of_compact code63 adj63 witness63 scaled63 1
    adjChecked63.symm bfs63 scores63 margin63

private theorem key63 : MostafaFinal.ScoresOn 3 [[16, 289, 292, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code63 [16, 289, 292, 548] (Eq.refl [16, 289, 292, 548]) (by decide) (by decide +kernel) checked63


private def code64 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 5, 3].get⟩
private def adj64 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 4], [3, 8, 10, 11], [1, 2], [1, 5], [4, 6], [5, 7], [6, 11], [2, 9], [8, 10], [2, 9], [2, 7]]
private def witness64 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled64 : Vector Nat 12 := #v[0, 76, 122, 70, 34, 24, 26, 36, 18, 2, 18, 50]
private theorem bfs64 : bfsCheck 12 (adjData adj64) (witnessData witness64) = true := Eq.refl true
private theorem scores64 : scoresCheck 12 4 (witnessData witness64) scaled64.toList = true := Eq.refl true
private theorem margin64 : marginCheck 12 (adjData adj64) scaled64.toList = true := Eq.refl true
private def vertices64 : Vector code64.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code64.extra 2))⟩]
private def edges64 : List (code64.Vertex × code64.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code64.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code64.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code64.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inl 2)]
private theorem increasing64 : MostafaCompact.increasing (vertices64.toList.map (vertexKey code64)) = true := Eq.refl true
private theorem verticesChecked64 : (letI := codeOrder code64; vertexVector code64.Vertex) = vertices64 :=
  vertexVector_of_increasing code64 vertices64 increasing64
private theorem edgesChecked64 : ((orderedEdges code64) == edges64) = true := Eq.refl true
private theorem adjRaw64 : ((predecessorsFrom code64 vertices64 edges64).toList == adj64.toList) = true := Eq.refl true
private theorem adjChecked64 : (letI := codeOrder code64; indexedPredecessors code64.graph) = adj64 := by
  rw [← predecessorsFrom_eq, verticesChecked64, beq_iff_eq.mp edgesChecked64]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw64)
private theorem checked64 :
    4 * codeD code64 < (Fintype.card code64.Vertex - 6) * codeC code64 :=
  MostafaFinal.strict_of_compact code64 adj64 witness64 scaled64 4
    adjChecked64.symm bfs64 scores64 margin64

private theorem key64 : MostafaFinal.ScoresOn 3 [[16, 289, 293, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code64 [16, 289, 293, 547] (Eq.refl [16, 289, 293, 547]) (by decide) (by decide +kernel) checked64


private def code65 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 2, 5].get⟩
private def adj65 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [4, 6, 7, 11], [1, 4], [2, 3], [1, 6], [2, 5], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10]]
private def witness65 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 4), (6, 4), (3, 2), (5, 2), (4, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled65 : Vector Nat 12 := #v[0, 48, 136, 34, 50, 34, 50, 44, 20, 8, 20, 44]
private theorem bfs65 : bfsCheck 12 (adjData adj65) (witnessData witness65) = true := Eq.refl true
private theorem scores65 : scoresCheck 12 4 (witnessData witness65) scaled65.toList = true := Eq.refl true
private theorem margin65 : marginCheck 12 (adjData adj65) scaled65.toList = true := Eq.refl true
private def vertices65 : Vector code65.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code65.extra 3))⟩]
private def edges65 : List (code65.Vertex × code65.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code65.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inl 2)]
private theorem increasing65 : MostafaCompact.increasing (vertices65.toList.map (vertexKey code65)) = true := Eq.refl true
private theorem verticesChecked65 : (letI := codeOrder code65; vertexVector code65.Vertex) = vertices65 :=
  vertexVector_of_increasing code65 vertices65 increasing65
private theorem edgesChecked65 : ((orderedEdges code65) == edges65) = true := Eq.refl true
private theorem adjRaw65 : ((predecessorsFrom code65 vertices65 edges65).toList == adj65.toList) = true := Eq.refl true
private theorem adjChecked65 : (letI := codeOrder code65; indexedPredecessors code65.graph) = adj65 := by
  rw [← predecessorsFrom_eq, verticesChecked65, beq_iff_eq.mp edgesChecked65]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw65)
private theorem checked65 :
    4 * codeD code65 < (Fintype.card code65.Vertex - 6) * codeC code65 :=
  MostafaFinal.strict_of_compact code65 adj65 witness65 scaled65 4
    adjChecked65.symm bfs65 scores65 margin65

private theorem key65 : MostafaFinal.ScoresOn 3 [[16, 290, 290, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code65 [16, 290, 290, 549] (Eq.refl [16, 290, 290, 549]) (by decide) (by decide +kernel) checked65


private def code66 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 3, 4].get⟩
private def adj66 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [4, 7, 8, 11], [1, 4], [2, 3], [1, 6], [5, 7], [2, 6], [2, 9], [8, 10], [9, 11], [2, 10]]
private def witness66 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled66 : Vector Nat 12 := #v[0, 13, 32, 13, 16, 5, 8, 11, 8, 1, 1, 8]
private theorem bfs66 : bfsCheck 12 (adjData adj66) (witnessData witness66) = true := Eq.refl true
private theorem scores66 : scoresCheck 12 1 (witnessData witness66) scaled66.toList = true := Eq.refl true
private theorem margin66 : marginCheck 12 (adjData adj66) scaled66.toList = true := Eq.refl true
private def vertices66 : Vector code66.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code66.extra 3))⟩]
private def edges66 : List (code66.Vertex × code66.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code66.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code66.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inl 2)]
private theorem increasing66 : MostafaCompact.increasing (vertices66.toList.map (vertexKey code66)) = true := Eq.refl true
private theorem verticesChecked66 : (letI := codeOrder code66; vertexVector code66.Vertex) = vertices66 :=
  vertexVector_of_increasing code66 vertices66 increasing66
private theorem edgesChecked66 : ((orderedEdges code66) == edges66) = true := Eq.refl true
private theorem adjRaw66 : ((predecessorsFrom code66 vertices66 edges66).toList == adj66.toList) = true := Eq.refl true
private theorem adjChecked66 : (letI := codeOrder code66; indexedPredecessors code66.graph) = adj66 := by
  rw [← predecessorsFrom_eq, verticesChecked66, beq_iff_eq.mp edgesChecked66]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw66)
private theorem checked66 :
    4 * codeD code66 < (Fintype.card code66.Vertex - 6) * codeC code66 :=
  MostafaFinal.strict_of_compact code66 adj66 witness66 scaled66 1
    adjChecked66.symm bfs66 scores66 margin66

private theorem key66 : MostafaFinal.ScoresOn 3 [[16, 290, 291, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code66 [16, 290, 291, 548] (Eq.refl [16, 290, 291, 548]) (by decide) (by decide +kernel) checked66


private def code67 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 4, 3].get⟩
private def adj67 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [4, 8, 9, 11], [1, 4], [2, 3], [1, 6], [5, 7], [6, 8], [2, 7], [2, 10], [9, 11], [2, 10]]
private def witness67 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (6, 4), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled67 : Vector Nat 12 := #v[0, 64, 118, 58, 66, 28, 30, 38, 48, 18, 2, 18]
private theorem bfs67 : bfsCheck 12 (adjData adj67) (witnessData witness67) = true := Eq.refl true
private theorem scores67 : scoresCheck 12 4 (witnessData witness67) scaled67.toList = true := Eq.refl true
private theorem margin67 : marginCheck 12 (adjData adj67) scaled67.toList = true := Eq.refl true
private def vertices67 : Vector code67.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code67.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code67.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code67.extra 3))⟩]
private def edges67 : List (code67.Vertex × code67.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code67.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code67.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code67.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code67.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code67.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code67.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code67.extra 3))⟩, Sum.inl 2)]
private theorem increasing67 : MostafaCompact.increasing (vertices67.toList.map (vertexKey code67)) = true := Eq.refl true
private theorem verticesChecked67 : (letI := codeOrder code67; vertexVector code67.Vertex) = vertices67 :=
  vertexVector_of_increasing code67 vertices67 increasing67
private theorem edgesChecked67 : ((orderedEdges code67) == edges67) = true := Eq.refl true
private theorem adjRaw67 : ((predecessorsFrom code67 vertices67 edges67).toList == adj67.toList) = true := Eq.refl true
private theorem adjChecked67 : (letI := codeOrder code67; indexedPredecessors code67.graph) = adj67 := by
  rw [← predecessorsFrom_eq, verticesChecked67, beq_iff_eq.mp edgesChecked67]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw67)
private theorem checked67 :
    4 * codeD code67 < (Fintype.card code67.Vertex - 6) * codeC code67 :=
  MostafaFinal.strict_of_compact code67 adj67 witness67 scaled67 4
    adjChecked67.symm bfs67 scores67 margin67

private theorem key67 : MostafaFinal.ScoresOn 3 [[16, 290, 292, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code67 [16, 290, 292, 547] (Eq.refl [16, 290, 292, 547]) (by decide) (by decide +kernel) checked67


private def code68 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 3, 3, 3].get⟩
private def adj68 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 8, 9, 11], [1, 4], [3, 5], [2, 4], [1, 7], [6, 8], [2, 7], [2, 10], [9, 11], [2, 10]]
private def witness68 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (7, 4), (6, 2)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 4), (6, 4), (2, 2), (5, 2), (4, 2), (3, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled68 : Vector Nat 12 := #v[0, 58, 116, 40, 48, 56, 40, 48, 56, 18, 2, 18]
private theorem bfs68 : bfsCheck 12 (adjData adj68) (witnessData witness68) = true := Eq.refl true
private theorem scores68 : scoresCheck 12 4 (witnessData witness68) scaled68.toList = true := Eq.refl true
private theorem margin68 : marginCheck 12 (adjData adj68) scaled68.toList = true := Eq.refl true
private def vertices68 : Vector code68.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code68.extra 3))⟩]
private def edges68 : List (code68.Vertex × code68.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code68.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code68.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code68.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code68.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inl 2)]
private theorem increasing68 : MostafaCompact.increasing (vertices68.toList.map (vertexKey code68)) = true := Eq.refl true
private theorem verticesChecked68 : (letI := codeOrder code68; vertexVector code68.Vertex) = vertices68 :=
  vertexVector_of_increasing code68 vertices68 increasing68
private theorem edgesChecked68 : ((orderedEdges code68) == edges68) = true := Eq.refl true
private theorem adjRaw68 : ((predecessorsFrom code68 vertices68 edges68).toList == adj68.toList) = true := Eq.refl true
private theorem adjChecked68 : (letI := codeOrder code68; indexedPredecessors code68.graph) = adj68 := by
  rw [← predecessorsFrom_eq, verticesChecked68, beq_iff_eq.mp edgesChecked68]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw68)
private theorem checked68 :
    4 * codeD code68 < (Fintype.card code68.Vertex - 6) * codeC code68 :=
  MostafaFinal.strict_of_compact code68 adj68 witness68 scaled68 4
    adjChecked68.symm bfs68 scores68 margin68

private theorem key68 : MostafaFinal.ScoresOn 3 [[16, 291, 291, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code68 [16, 291, 291, 547] (Eq.refl [16, 291, 291, 547]) (by decide) (by decide +kernel) checked68


private def code69 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 2, 6].get⟩
private def adj69 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6, 11], [2, 5], [3, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness69 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled69 : Vector Nat 12 := #v[0, 20, 43, 69, 3, 7, 26, 16, 6, 6, 16, 26]
private theorem bfs69 : bfsCheck 12 (adjData adj69) (witnessData witness69) = true := Eq.refl true
private theorem scores69 : scoresCheck 12 2 (witnessData witness69) scaled69.toList = true := Eq.refl true
private theorem margin69 : marginCheck 12 (adjData adj69) scaled69.toList = true := Eq.refl true
private def vertices69 : Vector code69.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code69.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code69.extra 3))⟩]
private def edges69 : List (code69.Vertex × code69.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code69.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code69.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inl 2)]
private theorem increasing69 : MostafaCompact.increasing (vertices69.toList.map (vertexKey code69)) = true := Eq.refl true
private theorem verticesChecked69 : (letI := codeOrder code69; vertexVector code69.Vertex) = vertices69 :=
  vertexVector_of_increasing code69 vertices69 increasing69
private theorem edgesChecked69 : ((orderedEdges code69) == edges69) = true := Eq.refl true
private theorem adjRaw69 : ((predecessorsFrom code69 vertices69 edges69).toList == adj69.toList) = true := Eq.refl true
private theorem adjChecked69 : (letI := codeOrder code69; indexedPredecessors code69.graph) = adj69 := by
  rw [← predecessorsFrom_eq, verticesChecked69, beq_iff_eq.mp edgesChecked69]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw69)
private theorem checked69 :
    4 * codeD code69 < (Fintype.card code69.Vertex - 6) * codeC code69 :=
  MostafaFinal.strict_of_compact code69 adj69 witness69 scaled69 2
    adjChecked69.symm bfs69 scores69 margin69

private theorem key69 : MostafaFinal.ScoresOn 3 [[17, 288, 290, 550]] :=
  MostafaFinal.scoresOn_singleton_of_serial code69 [17, 288, 290, 550] (Eq.refl [17, 288, 290, 550]) (by decide) (by decide +kernel) checked69


private def code70 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 3, 5].get⟩
private def adj70 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 6, 7, 11], [2, 5], [4, 6], [3, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness70 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (5, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled70 : Vector Nat 12 := #v[0, 20, 48, 70, 6, 2, 12, 22, 10, 4, 10, 22]
private theorem bfs70 : bfsCheck 12 (adjData adj70) (witnessData witness70) = true := Eq.refl true
private theorem scores70 : scoresCheck 12 2 (witnessData witness70) scaled70.toList = true := Eq.refl true
private theorem margin70 : marginCheck 12 (adjData adj70) scaled70.toList = true := Eq.refl true
private def vertices70 : Vector code70.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code70.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code70.extra 3))⟩]
private def edges70 : List (code70.Vertex × code70.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code70.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code70.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inl 2)]
private theorem increasing70 : MostafaCompact.increasing (vertices70.toList.map (vertexKey code70)) = true := Eq.refl true
private theorem verticesChecked70 : (letI := codeOrder code70; vertexVector code70.Vertex) = vertices70 :=
  vertexVector_of_increasing code70 vertices70 increasing70
private theorem edgesChecked70 : ((orderedEdges code70) == edges70) = true := Eq.refl true
private theorem adjRaw70 : ((predecessorsFrom code70 vertices70 edges70).toList == adj70.toList) = true := Eq.refl true
private theorem adjChecked70 : (letI := codeOrder code70; indexedPredecessors code70.graph) = adj70 := by
  rw [← predecessorsFrom_eq, verticesChecked70, beq_iff_eq.mp edgesChecked70]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw70)
private theorem checked70 :
    4 * codeD code70 < (Fintype.card code70.Vertex - 6) * codeC code70 :=
  MostafaFinal.strict_of_compact code70 adj70 witness70 scaled70 2
    adjChecked70.symm bfs70 scores70 margin70

private theorem key70 : MostafaFinal.ScoresOn 3 [[17, 288, 291, 549]] :=
  MostafaFinal.scoresOn_singleton_of_serial code70 [17, 288, 291, 549] (Eq.refl [17, 288, 291, 549]) (by decide) (by decide +kernel) checked70


private def code71 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 4, 4].get⟩
private def adj71 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 7, 8, 11], [2, 5], [4, 6], [5, 7], [3, 6], [3, 9], [8, 10], [9, 11], [3, 10]]
private def witness71 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled71 : Vector Nat 12 := #v[0, 20, 52, 68, 14, 6, 8, 18, 16, 2, 2, 16]
private theorem bfs71 : bfsCheck 12 (adjData adj71) (witnessData witness71) = true := Eq.refl true
private theorem scores71 : scoresCheck 12 2 (witnessData witness71) scaled71.toList = true := Eq.refl true
private theorem margin71 : marginCheck 12 (adjData adj71) scaled71.toList = true := Eq.refl true
private def vertices71 : Vector code71.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code71.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code71.extra 3))⟩]
private def edges71 : List (code71.Vertex × code71.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code71.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code71.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inl 2)]
private theorem increasing71 : MostafaCompact.increasing (vertices71.toList.map (vertexKey code71)) = true := Eq.refl true
private theorem verticesChecked71 : (letI := codeOrder code71; vertexVector code71.Vertex) = vertices71 :=
  vertexVector_of_increasing code71 vertices71 increasing71
private theorem edgesChecked71 : ((orderedEdges code71) == edges71) = true := Eq.refl true
private theorem adjRaw71 : ((predecessorsFrom code71 vertices71 edges71).toList == adj71.toList) = true := Eq.refl true
private theorem adjChecked71 : (letI := codeOrder code71; indexedPredecessors code71.graph) = adj71 := by
  rw [← predecessorsFrom_eq, verticesChecked71, beq_iff_eq.mp edgesChecked71]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw71)
private theorem checked71 :
    4 * codeD code71 < (Fintype.card code71.Vertex - 6) * codeC code71 :=
  MostafaFinal.strict_of_compact code71 adj71 witness71 scaled71 2
    adjChecked71.symm bfs71 scores71 margin71

private theorem key71 : MostafaFinal.ScoresOn 3 [[17, 288, 292, 548]] :=
  MostafaFinal.scoresOn_singleton_of_serial code71 [17, 288, 292, 548] (Eq.refl [17, 288, 292, 548]) (by decide) (by decide +kernel) checked71


private def code72 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 5, 3].get⟩
private def adj72 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 8, 10, 11], [2, 5], [4, 6], [5, 7], [6, 11], [3, 9], [8, 10], [3, 9], [3, 7]]
private def witness72 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled72 : Vector Nat 12 := #v[0, 20, 54, 63, 20, 10, 6, 12, 9, 1, 9, 22]
private theorem bfs72 : bfsCheck 12 (adjData adj72) (witnessData witness72) = true := Eq.refl true
private theorem scores72 : scoresCheck 12 2 (witnessData witness72) scaled72.toList = true := Eq.refl true
private theorem margin72 : marginCheck 12 (adjData adj72) scaled72.toList = true := Eq.refl true
private def vertices72 : Vector code72.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code72.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code72.extra 2))⟩]
private def edges72 : List (code72.Vertex × code72.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code72.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code72.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code72.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code72.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inl 2)]
private theorem increasing72 : MostafaCompact.increasing (vertices72.toList.map (vertexKey code72)) = true := Eq.refl true
private theorem verticesChecked72 : (letI := codeOrder code72; vertexVector code72.Vertex) = vertices72 :=
  vertexVector_of_increasing code72 vertices72 increasing72
private theorem edgesChecked72 : ((orderedEdges code72) == edges72) = true := Eq.refl true
private theorem adjRaw72 : ((predecessorsFrom code72 vertices72 edges72).toList == adj72.toList) = true := Eq.refl true
private theorem adjChecked72 : (letI := codeOrder code72; indexedPredecessors code72.graph) = adj72 := by
  rw [← predecessorsFrom_eq, verticesChecked72, beq_iff_eq.mp edgesChecked72]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw72)
private theorem checked72 :
    4 * codeD code72 < (Fintype.card code72.Vertex - 6) * codeC code72 :=
  MostafaFinal.strict_of_compact code72 adj72 witness72 scaled72 2
    adjChecked72.symm bfs72 scores72 margin72

private theorem key72 : MostafaFinal.ScoresOn 3 [[17, 288, 293, 547]] :=
  MostafaFinal.scoresOn_singleton_of_serial code72 [17, 288, 293, 547] (Eq.refl [17, 288, 293, 547]) (by decide) (by decide +kernel) checked72


private def code73 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 1, 6].get⟩
private def adj73 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 5], [4, 5, 6, 11], [2, 3], [2, 3], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]
private def witness73 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled73 : Vector Nat 12 := #v[0, 20, 37, 67, 21, 21, 26, 16, 6, 6, 16, 26]
private theorem bfs73 : bfsCheck 12 (adjData adj73) (witnessData witness73) = true := Eq.refl true
private theorem scores73 : scoresCheck 12 2 (witnessData witness73) scaled73.toList = true := Eq.refl true
private theorem margin73 : marginCheck 12 (adjData adj73) scaled73.toList = true := Eq.refl true
private def vertices73 : Vector code73.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code73.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code73.extra 3))⟩]
private def edges73 : List (code73.Vertex × code73.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code73.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code73.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inl 2)]
private theorem increasing73 : MostafaCompact.increasing (vertices73.toList.map (vertexKey code73)) = true := Eq.refl true
private theorem verticesChecked73 : (letI := codeOrder code73; vertexVector code73.Vertex) = vertices73 :=
  vertexVector_of_increasing code73 vertices73 increasing73
private theorem edgesChecked73 : ((orderedEdges code73) == edges73) = true := Eq.refl true
private theorem adjRaw73 : ((predecessorsFrom code73 vertices73 edges73).toList == adj73.toList) = true := Eq.refl true
private theorem adjChecked73 : (letI := codeOrder code73; indexedPredecessors code73.graph) = adj73 := by
  rw [← predecessorsFrom_eq, verticesChecked73, beq_iff_eq.mp edgesChecked73]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw73)
private theorem checked73 :
    4 * codeD code73 < (Fintype.card code73.Vertex - 6) * codeC code73 :=
  MostafaFinal.strict_of_compact code73 adj73 witness73 scaled73 2
    adjChecked73.symm bfs73 scores73 margin73

private theorem key73 : MostafaFinal.ScoresOn 3 [[17, 289, 289, 550]] :=
  MostafaFinal.scoresOn_singleton_of_serial code73 [17, 289, 289, 550] (Eq.refl [17, 289, 289, 550]) (by decide) (by decide +kernel) checked73

def keys : List (List ℕ) := [[16, 288, 293, 548],
  [16, 288, 294, 547],
  [16, 289, 289, 551],
  [16, 289, 290, 550],
  [16, 289, 291, 549],
  [16, 289, 292, 548],
  [16, 289, 293, 547],
  [16, 290, 290, 549],
  [16, 290, 291, 548],
  [16, 290, 292, 547],
  [16, 291, 291, 547],
  [17, 288, 290, 550],
  [17, 288, 291, 549],
  [17, 288, 292, 548],
  [17, 288, 293, 547],
  [17, 289, 289, 550]]

theorem all_strict : MostafaFinal.ScoresOn 3 keys := by
  exact MostafaFinal.scoresOn_append.mpr
      ⟨key58, MostafaFinal.scoresOn_append.mpr
        ⟨key59, MostafaFinal.scoresOn_append.mpr
          ⟨key60, MostafaFinal.scoresOn_append.mpr
            ⟨key61, MostafaFinal.scoresOn_append.mpr
              ⟨key62, MostafaFinal.scoresOn_append.mpr
                ⟨key63, MostafaFinal.scoresOn_append.mpr
                  ⟨key64, MostafaFinal.scoresOn_append.mpr
                    ⟨key65, MostafaFinal.scoresOn_append.mpr
                      ⟨key66, MostafaFinal.scoresOn_append.mpr
                        ⟨key67, MostafaFinal.scoresOn_append.mpr
                          ⟨key68, MostafaFinal.scoresOn_append.mpr
                            ⟨key69, MostafaFinal.scoresOn_append.mpr
                              ⟨key70, MostafaFinal.scoresOn_append.mpr
                                ⟨key71, MostafaFinal.scoresOn_append.mpr
                                  ⟨key72, key73⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Orbit3At58N16
