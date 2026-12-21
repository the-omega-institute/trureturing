/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1644N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1644 through 1655. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1644N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1644 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 1, 4].get⟩

private def adj1644 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 11], [9, 10, 14], [2, 7], [6, 8], [7, 9], [5, 8], [4, 5], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1644 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1644 : Vector Nat 15 := #v[0, 26, 87, 48, 77, 47, 29, 20, 17, 21, 34, 28, 16, 10, 16]

private theorem bfs1644 : bfsCheck 15 (adjData adj1644) (witnessData witness1644) = true := Eq.refl true

private theorem scores1644 : scoresCheck 15 2 (witnessData witness1644) scaled1644.toList = true := Eq.refl true

private theorem margin1644 : marginCheck 15 (adjData adj1644) scaled1644.toList = true := Eq.refl true

private def vertices1644 : Vector code1644.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1644.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1644.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1644.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1644.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1644.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1644.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1644.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1644.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1644.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1644.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1644.extra 4))⟩]

private def edges1644 : List (code1644.Vertex × code1644.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1644.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1644.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1644.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1644.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1644.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1644.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1644.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1644.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1644.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1644.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1644.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1644.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1644.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1644.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1644.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1644.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1644.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1644.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1644.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1644.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1644.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1644.extra 4))⟩, Sum.inl 3)]

private theorem increasing1644 : MostafaCompact.increasing (vertices1644.toList.map (vertexKey code1644)) = true := Eq.refl true

private theorem verticesChecked1644 : (letI := codeOrder code1644; vertexVector code1644.Vertex) = vertices1644 :=
  vertexVector_of_increasing code1644 vertices1644 increasing1644

private theorem edgesChecked1644 : ((orderedEdges code1644) == edges1644) = true := Eq.refl true

private theorem adjRaw1644 : ((predecessorsFrom code1644 vertices1644 edges1644).toList == adj1644.toList) = true := Eq.refl true

private theorem adjChecked1644 : (letI := codeOrder code1644; indexedPredecessors code1644.graph) = adj1644 := by
  rw [← predecessorsFrom_eq, verticesChecked1644, beq_iff_eq.mp edgesChecked1644]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1644)

private theorem serial1644 : serialCode code1644 = [18, 288, 308, 561, 564] := Eq.refl [18, 288, 308, 561, 564]

private theorem decoded1644 : decodeKey 4 [18, 288, 308, 561, 564] = some code1644 := by
  rw [← serial1644]
  exact decodeKey_serial code1644 (by decide) (by decide +kernel)

private def code1645 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 2, 3].get⟩

private def adj1645 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 12], [9, 11, 14], [2, 7], [6, 8], [7, 9], [5, 8], [4, 11], [5, 10], [4, 13], [12, 14], [5, 13]]

private def witness1645 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1645 : Vector Nat 15 := #v[0, 26, 87, 48, 69, 33, 34, 26, 22, 21, 26, 20, 26, 18, 14]

private theorem bfs1645 : bfsCheck 15 (adjData adj1645) (witnessData witness1645) = true := Eq.refl true

private theorem scores1645 : scoresCheck 15 2 (witnessData witness1645) scaled1645.toList = true := Eq.refl true

private theorem margin1645 : marginCheck 15 (adjData adj1645) scaled1645.toList = true := Eq.refl true

private def vertices1645 : Vector code1645.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1645.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1645.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1645.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1645.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1645.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1645.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1645.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1645.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1645.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1645.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1645.extra 4))⟩]

private def edges1645 : List (code1645.Vertex × code1645.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1645.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1645.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1645.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1645.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1645.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1645.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1645.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1645.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1645.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1645.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1645.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1645.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1645.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1645.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1645.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1645.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1645.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1645.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1645.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1645.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1645.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1645.extra 4))⟩, Sum.inl 3)]

private theorem increasing1645 : MostafaCompact.increasing (vertices1645.toList.map (vertexKey code1645)) = true := Eq.refl true

private theorem verticesChecked1645 : (letI := codeOrder code1645; vertexVector code1645.Vertex) = vertices1645 :=
  vertexVector_of_increasing code1645 vertices1645 increasing1645

private theorem edgesChecked1645 : ((orderedEdges code1645) == edges1645) = true := Eq.refl true

private theorem adjRaw1645 : ((predecessorsFrom code1645 vertices1645 edges1645).toList == adj1645.toList) = true := Eq.refl true

private theorem adjChecked1645 : (letI := codeOrder code1645; indexedPredecessors code1645.graph) = adj1645 := by
  rw [← predecessorsFrom_eq, verticesChecked1645, beq_iff_eq.mp edgesChecked1645]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1645)

private theorem serial1645 : serialCode code1645 = [18, 288, 308, 562, 563] := Eq.refl [18, 288, 308, 562, 563]

private theorem decoded1645 : decodeKey 4 [18, 288, 308, 562, 563] = some code1645 := by
  rw [← serial1645]
  exact decodeKey_serial code1645 (by decide) (by decide +kernel)

private def code1646 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 5, 0, 4].get⟩

private def adj1646 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 11], [4, 10, 14], [2, 7], [6, 8], [7, 9], [8, 10], [5, 9], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1646 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1646 : Vector Nat 15 := #v[0, 78, 273, 144, 251, 188, 96, 59, 41, 51, 84, 75, 29, 20, 57]

private theorem bfs1646 : bfsCheck 15 (adjData adj1646) (witnessData witness1646) = true := Eq.refl true

private theorem scores1646 : scoresCheck 15 6 (witnessData witness1646) scaled1646.toList = true := Eq.refl true

private theorem margin1646 : marginCheck 15 (adjData adj1646) scaled1646.toList = true := Eq.refl true

private def vertices1646 : Vector code1646.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1646.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1646.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1646.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1646.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1646.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1646.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1646.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1646.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1646.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1646.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1646.extra 4))⟩]

private def edges1646 : List (code1646.Vertex × code1646.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1646.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1646.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1646.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1646.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1646.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1646.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1646.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1646.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1646.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1646.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1646.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1646.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1646.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1646.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1646.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1646.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1646.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1646.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1646.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1646.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1646.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1646.extra 4))⟩, Sum.inl 3)]

private theorem increasing1646 : MostafaCompact.increasing (vertices1646.toList.map (vertexKey code1646)) = true := Eq.refl true

private theorem verticesChecked1646 : (letI := codeOrder code1646; vertexVector code1646.Vertex) = vertices1646 :=
  vertexVector_of_increasing code1646 vertices1646 increasing1646

private theorem edgesChecked1646 : ((orderedEdges code1646) == edges1646) = true := Eq.refl true

private theorem adjRaw1646 : ((predecessorsFrom code1646 vertices1646 edges1646).toList == adj1646.toList) = true := Eq.refl true

private theorem adjChecked1646 : (letI := codeOrder code1646; indexedPredecessors code1646.graph) = adj1646 := by
  rw [← predecessorsFrom_eq, verticesChecked1646, beq_iff_eq.mp edgesChecked1646]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1646)

private theorem serial1646 : serialCode code1646 = [18, 288, 309, 560, 564] := Eq.refl [18, 288, 309, 560, 564]

private theorem decoded1646 : decodeKey 4 [18, 288, 309, 560, 564] = some code1646 := by
  rw [← serial1646]
  exact decodeKey_serial code1646 (by decide) (by decide +kernel)

private def code1647 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 5, 1, 3].get⟩

private def adj1647 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 12], [10, 11, 14], [2, 7], [6, 8], [7, 9], [8, 11], [4, 5], [5, 9], [4, 13], [12, 14], [5, 13]]

private def witness1647 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (7, 1), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1647 : Vector Nat 15 := #v[0, 26, 90, 48, 72, 45, 36, 26, 20, 18, 33, 24, 21, 11, 12]

private theorem bfs1647 : bfsCheck 15 (adjData adj1647) (witnessData witness1647) = true := Eq.refl true

private theorem scores1647 : scoresCheck 15 2 (witnessData witness1647) scaled1647.toList = true := Eq.refl true

private theorem margin1647 : marginCheck 15 (adjData adj1647) scaled1647.toList = true := Eq.refl true

private def vertices1647 : Vector code1647.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1647.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1647.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1647.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1647.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1647.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1647.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1647.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1647.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1647.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1647.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1647.extra 4))⟩]

private def edges1647 : List (code1647.Vertex × code1647.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1647.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1647.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1647.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1647.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1647.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1647.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1647.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1647.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1647.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1647.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1647.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1647.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1647.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1647.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1647.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1647.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1647.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1647.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1647.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1647.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1647.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1647.extra 4))⟩, Sum.inl 3)]

private theorem increasing1647 : MostafaCompact.increasing (vertices1647.toList.map (vertexKey code1647)) = true := Eq.refl true

private theorem verticesChecked1647 : (letI := codeOrder code1647; vertexVector code1647.Vertex) = vertices1647 :=
  vertexVector_of_increasing code1647 vertices1647 increasing1647

private theorem edgesChecked1647 : ((orderedEdges code1647) == edges1647) = true := Eq.refl true

private theorem adjRaw1647 : ((predecessorsFrom code1647 vertices1647 edges1647).toList == adj1647.toList) = true := Eq.refl true

private theorem adjChecked1647 : (letI := codeOrder code1647; indexedPredecessors code1647.graph) = adj1647 := by
  rw [← predecessorsFrom_eq, verticesChecked1647, beq_iff_eq.mp edgesChecked1647]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1647)

private theorem serial1647 : serialCode code1647 = [18, 288, 309, 561, 563] := Eq.refl [18, 288, 309, 561, 563]

private theorem decoded1647 : decodeKey 4 [18, 288, 309, 561, 563] = some code1647 := by
  rw [← serial1647]
  exact decodeKey_serial code1647 (by decide) (by decide +kernel)

private def code1648 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 5, 2, 2].get⟩

private def adj1648 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 13], [11, 12, 14], [2, 7], [6, 8], [7, 9], [8, 12], [4, 11], [5, 10], [5, 9], [4, 14], [5, 13]]

private def witness1648 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (6, 1), (8, 3), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (7, 3), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (5, 3), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 3), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (1, 1), (2, 1), (4, 2), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (0, 1), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (5, 3), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 3), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 3), (7, 3), (5, 3), (6, 3), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1648 : Vector Nat 15 := #v[0, 78, 270, 144, 200, 110, 118, 90, 72, 64, 72, 54, 72, 72, 54]

private theorem bfs1648 : bfsCheck 15 (adjData adj1648) (witnessData witness1648) = true := Eq.refl true

private theorem scores1648 : scoresCheck 15 6 (witnessData witness1648) scaled1648.toList = true := Eq.refl true

private theorem margin1648 : marginCheck 15 (adjData adj1648) scaled1648.toList = true := Eq.refl true

private def vertices1648 : Vector code1648.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1648.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1648.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1648.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1648.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1648.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1648.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1648.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1648.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1648.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1648.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1648.extra 4))⟩]

private def edges1648 : List (code1648.Vertex × code1648.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1648.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1648.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1648.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1648.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1648.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1648.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1648.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1648.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1648.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1648.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1648.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1648.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1648.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1648.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1648.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1648.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1648.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1648.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1648.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1648.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1648.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1648.extra 4))⟩, Sum.inl 3)]

private theorem increasing1648 : MostafaCompact.increasing (vertices1648.toList.map (vertexKey code1648)) = true := Eq.refl true

private theorem verticesChecked1648 : (letI := codeOrder code1648; vertexVector code1648.Vertex) = vertices1648 :=
  vertexVector_of_increasing code1648 vertices1648 increasing1648

private theorem edgesChecked1648 : ((orderedEdges code1648) == edges1648) = true := Eq.refl true

private theorem adjRaw1648 : ((predecessorsFrom code1648 vertices1648 edges1648).toList == adj1648.toList) = true := Eq.refl true

private theorem adjChecked1648 : (letI := codeOrder code1648; indexedPredecessors code1648.graph) = adj1648 := by
  rw [← predecessorsFrom_eq, verticesChecked1648, beq_iff_eq.mp edgesChecked1648]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1648)

private theorem serial1648 : serialCode code1648 = [18, 288, 309, 562, 562] := Eq.refl [18, 288, 309, 562, 562]

private theorem decoded1648 : decodeKey 4 [18, 288, 309, 562, 562] = some code1648 := by
  rw [← serial1648]
  exact decodeKey_serial code1648 (by decide) (by decide +kernel)

private def code1649 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 6, 0, 3].get⟩

private def adj1649 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 11], [4, 13, 14], [2, 7], [6, 8], [7, 9], [8, 10], [9, 14], [4, 12], [11, 13], [5, 12], [5, 10]]

private def witness1649 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1649 : Vector Nat 15 := #v[0, 26, 93, 48, 77, 59, 39, 27, 18, 15, 21, 15, 2, 9, 33]

private theorem bfs1649 : bfsCheck 15 (adjData adj1649) (witnessData witness1649) = true := Eq.refl true

private theorem scores1649 : scoresCheck 15 2 (witnessData witness1649) scaled1649.toList = true := Eq.refl true

private theorem margin1649 : marginCheck 15 (adjData adj1649) scaled1649.toList = true := Eq.refl true

private def vertices1649 : Vector code1649.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1649.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1649.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1649.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1649.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1649.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1649.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1649.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1649.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1649.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1649.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1649.extra 2))⟩]

private def edges1649 : List (code1649.Vertex × code1649.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1649.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1649.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1649.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1649.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1649.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1649.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1649.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1649.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1649.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1649.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1649.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1649.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1649.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1649.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1649.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1649.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1649.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1649.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1649.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1649.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1649.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1649.extra 4))⟩, Sum.inl 3)]

private theorem increasing1649 : MostafaCompact.increasing (vertices1649.toList.map (vertexKey code1649)) = true := Eq.refl true

private theorem verticesChecked1649 : (letI := codeOrder code1649; vertexVector code1649.Vertex) = vertices1649 :=
  vertexVector_of_increasing code1649 vertices1649 increasing1649

private theorem edgesChecked1649 : ((orderedEdges code1649) == edges1649) = true := Eq.refl true

private theorem adjRaw1649 : ((predecessorsFrom code1649 vertices1649 edges1649).toList == adj1649.toList) = true := Eq.refl true

private theorem adjChecked1649 : (letI := codeOrder code1649; indexedPredecessors code1649.graph) = adj1649 := by
  rw [← predecessorsFrom_eq, verticesChecked1649, beq_iff_eq.mp edgesChecked1649]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1649)

private theorem serial1649 : serialCode code1649 = [18, 288, 310, 560, 563] := Eq.refl [18, 288, 310, 560, 563]

private theorem decoded1649 : decodeKey 4 [18, 288, 310, 560, 563] = some code1649 := by
  rw [← serial1649]
  exact decodeKey_serial code1649 (by decide) (by decide +kernel)

private def code1650 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 6, 1, 2].get⟩

private def adj1650 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 12], [10, 13, 14], [2, 7], [6, 8], [7, 9], [8, 11], [4, 5], [9, 14], [4, 13], [5, 12], [5, 11]]

private def witness1650 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (8, 2), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 1), (5, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1650 : Vector Nat 15 := #v[0, 26, 92, 48, 65, 41, 43, 33, 25, 21, 31, 22, 14, 8, 29]

private theorem bfs1650 : bfsCheck 15 (adjData adj1650) (witnessData witness1650) = true := Eq.refl true

private theorem scores1650 : scoresCheck 15 2 (witnessData witness1650) scaled1650.toList = true := Eq.refl true

private theorem margin1650 : marginCheck 15 (adjData adj1650) scaled1650.toList = true := Eq.refl true

private def vertices1650 : Vector code1650.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1650.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1650.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1650.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1650.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1650.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1650.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1650.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1650.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1650.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1650.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1650.extra 2))⟩]

private def edges1650 : List (code1650.Vertex × code1650.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1650.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1650.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1650.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1650.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1650.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1650.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1650.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1650.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1650.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1650.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1650.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1650.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1650.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1650.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1650.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1650.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1650.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1650.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1650.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1650.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1650.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1650.extra 4))⟩, Sum.inl 3)]

private theorem increasing1650 : MostafaCompact.increasing (vertices1650.toList.map (vertexKey code1650)) = true := Eq.refl true

private theorem verticesChecked1650 : (letI := codeOrder code1650; vertexVector code1650.Vertex) = vertices1650 :=
  vertexVector_of_increasing code1650 vertices1650 increasing1650

private theorem edgesChecked1650 : ((orderedEdges code1650) == edges1650) = true := Eq.refl true

private theorem adjRaw1650 : ((predecessorsFrom code1650 vertices1650 edges1650).toList == adj1650.toList) = true := Eq.refl true

private theorem adjChecked1650 : (letI := codeOrder code1650; indexedPredecessors code1650.graph) = adj1650 := by
  rw [← predecessorsFrom_eq, verticesChecked1650, beq_iff_eq.mp edgesChecked1650]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1650)

private theorem serial1650 : serialCode code1650 = [18, 288, 310, 561, 562] := Eq.refl [18, 288, 310, 561, 562]

private theorem decoded1650 : decodeKey 4 [18, 288, 310, 561, 562] = some code1650 := by
  rw [← serial1650]
  exact decodeKey_serial code1650 (by decide) (by decide +kernel)

private def code1651 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 7, 0, 2].get⟩

private def adj1651 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 11], [4, 12, 14], [2, 7], [6, 8], [7, 9], [8, 10], [9, 13], [4, 12], [5, 11], [10, 14], [5, 13]]

private def witness1651 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (5, 1), (6, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (4, 1), (5, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (3, 1), (4, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 3), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 3), (5, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (0, 1), (1, 1), (4, 2), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1651 : Vector Nat 15 := #v[0, 78, 282, 144, 209, 164, 135, 105, 77, 59, 60, 23, 14, 81, 111]

private theorem bfs1651 : bfsCheck 15 (adjData adj1651) (witnessData witness1651) = true := Eq.refl true

private theorem scores1651 : scoresCheck 15 6 (witnessData witness1651) scaled1651.toList = true := Eq.refl true

private theorem margin1651 : marginCheck 15 (adjData adj1651) scaled1651.toList = true := Eq.refl true

private def vertices1651 : Vector code1651.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1651.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1651.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1651.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1651.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1651.extra 2))⟩]

private def edges1651 : List (code1651.Vertex × code1651.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1651.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1651.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1651.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1651.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1651.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1651.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1651.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1651.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1651.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1651.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1651.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1651.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1651.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1651.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1651.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1651.extra 4))⟩, Sum.inl 3)]

private theorem increasing1651 : MostafaCompact.increasing (vertices1651.toList.map (vertexKey code1651)) = true := Eq.refl true

private theorem verticesChecked1651 : (letI := codeOrder code1651; vertexVector code1651.Vertex) = vertices1651 :=
  vertexVector_of_increasing code1651 vertices1651 increasing1651

private theorem edgesChecked1651 : ((orderedEdges code1651) == edges1651) = true := Eq.refl true

private theorem adjRaw1651 : ((predecessorsFrom code1651 vertices1651 edges1651).toList == adj1651.toList) = true := Eq.refl true

private theorem adjChecked1651 : (letI := codeOrder code1651; indexedPredecessors code1651.graph) = adj1651 := by
  rw [← predecessorsFrom_eq, verticesChecked1651, beq_iff_eq.mp edgesChecked1651]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1651)

private theorem serial1651 : serialCode code1651 = [18, 288, 311, 560, 562] := Eq.refl [18, 288, 311, 560, 562]

private theorem decoded1651 : decodeKey 4 [18, 288, 311, 560, 562] = some code1651 := by
  rw [← serial1651]
  exact decodeKey_serial code1651 (by decide) (by decide +kernel)

private def code1652 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 7, 1, 1].get⟩

private def adj1652 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 12], [10, 12, 14], [2, 7], [6, 8], [7, 9], [8, 11], [4, 5], [9, 13], [4, 5], [11, 14], [5, 13]]

private def witness1652 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (8, 1), (5, 1), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (7, 1), (4, 1), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 1), (2, 1), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 1), (3, 1), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 2), (1, 1), (4, 2), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (0, 1), (4, 2), (5, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (5, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1652 : Vector Nat 15 := #v[0, 26, 92, 48, 59, 41, 48, 40, 32, 26, 19, 22, 19, 24, 32]

private theorem bfs1652 : bfsCheck 15 (adjData adj1652) (witnessData witness1652) = true := Eq.refl true

private theorem scores1652 : scoresCheck 15 2 (witnessData witness1652) scaled1652.toList = true := Eq.refl true

private theorem margin1652 : marginCheck 15 (adjData adj1652) scaled1652.toList = true := Eq.refl true

private def vertices1652 : Vector code1652.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1652.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1652.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1652.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1652.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1652.extra 2))⟩]

private def edges1652 : List (code1652.Vertex × code1652.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1652.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1652.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1652.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1652.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1652.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1652.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1652.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1652.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1652.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1652.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1652.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1652.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1652.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1652.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1652.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1652.extra 4))⟩, Sum.inl 3)]

private theorem increasing1652 : MostafaCompact.increasing (vertices1652.toList.map (vertexKey code1652)) = true := Eq.refl true

private theorem verticesChecked1652 : (letI := codeOrder code1652; vertexVector code1652.Vertex) = vertices1652 :=
  vertexVector_of_increasing code1652 vertices1652 increasing1652

private theorem edgesChecked1652 : ((orderedEdges code1652) == edges1652) = true := Eq.refl true

private theorem adjRaw1652 : ((predecessorsFrom code1652 vertices1652 edges1652).toList == adj1652.toList) = true := Eq.refl true

private theorem adjChecked1652 : (letI := codeOrder code1652; indexedPredecessors code1652.graph) = adj1652 := by
  rw [← predecessorsFrom_eq, verticesChecked1652, beq_iff_eq.mp edgesChecked1652]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1652)

private theorem serial1652 : serialCode code1652 = [18, 288, 311, 561, 561] := Eq.refl [18, 288, 311, 561, 561]

private theorem decoded1652 : decodeKey 4 [18, 288, 311, 561, 561] = some code1652 := by
  rw [← serial1652]
  exact decodeKey_serial code1652 (by decide) (by decide +kernel)

private def code1653 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 0, 7].get⟩

private def adj1653 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 7, 14], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [6, 13]]

private def witness1653 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1653 : Vector Nat 15 := #v[0, 26, 68, 48, 62, 36, 62, 36, 42, 30, 18, 12, 18, 30, 42]

private theorem bfs1653 : bfsCheck 15 (adjData adj1653) (witnessData witness1653) = true := Eq.refl true

private theorem scores1653 : scoresCheck 15 2 (witnessData witness1653) scaled1653.toList = true := Eq.refl true

private theorem margin1653 : marginCheck 15 (adjData adj1653) scaled1653.toList = true := Eq.refl true

private def vertices1653 : Vector code1653.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1653.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1653.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1653.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1653.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1653.extra 4))⟩]

private def edges1653 : List (code1653.Vertex × code1653.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1653.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1653.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1653.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1653.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1653.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1653.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1653.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1653.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1653.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1653.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1653.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1653.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1653.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1653.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1653.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1653.extra 4))⟩, Sum.inl 3)]

private theorem increasing1653 : MostafaCompact.increasing (vertices1653.toList.map (vertexKey code1653)) = true := Eq.refl true

private theorem verticesChecked1653 : (letI := codeOrder code1653; vertexVector code1653.Vertex) = vertices1653 :=
  vertexVector_of_increasing code1653 vertices1653 increasing1653

private theorem edgesChecked1653 : ((orderedEdges code1653) == edges1653) = true := Eq.refl true

private theorem adjRaw1653 : ((predecessorsFrom code1653 vertices1653 edges1653).toList == adj1653.toList) = true := Eq.refl true

private theorem adjChecked1653 : (letI := codeOrder code1653; indexedPredecessors code1653.graph) = adj1653 := by
  rw [← predecessorsFrom_eq, verticesChecked1653, beq_iff_eq.mp edgesChecked1653]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1653)

private theorem serial1653 : serialCode code1653 = [18, 289, 305, 560, 567] := Eq.refl [18, 289, 305, 560, 567]

private theorem decoded1653 : decodeKey 4 [18, 289, 305, 560, 567] = some code1653 := by
  rw [← serial1653]
  exact decodeKey_serial code1653 (by decide) (by decide +kernel)

private def code1654 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 1, 6].get⟩

private def adj1654 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [7, 8, 14], [2, 6], [4, 6], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [6, 13]]

private def witness1654 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1654 : Vector Nat 15 := #v[0, 26, 74, 48, 57, 39, 57, 39, 18, 36, 24, 14, 14, 24, 36]

private theorem bfs1654 : bfsCheck 15 (adjData adj1654) (witnessData witness1654) = true := Eq.refl true

private theorem scores1654 : scoresCheck 15 2 (witnessData witness1654) scaled1654.toList = true := Eq.refl true

private theorem margin1654 : marginCheck 15 (adjData adj1654) scaled1654.toList = true := Eq.refl true

private def vertices1654 : Vector code1654.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1654.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1654.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1654.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1654.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1654.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1654.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1654.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1654.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1654.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1654.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1654.extra 4))⟩]

private def edges1654 : List (code1654.Vertex × code1654.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1654.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1654.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1654.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1654.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1654.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1654.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1654.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1654.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1654.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1654.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1654.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1654.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1654.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1654.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1654.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1654.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1654.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1654.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1654.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1654.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1654.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1654.extra 4))⟩, Sum.inl 3)]

private theorem increasing1654 : MostafaCompact.increasing (vertices1654.toList.map (vertexKey code1654)) = true := Eq.refl true

private theorem verticesChecked1654 : (letI := codeOrder code1654; vertexVector code1654.Vertex) = vertices1654 :=
  vertexVector_of_increasing code1654 vertices1654 increasing1654

private theorem edgesChecked1654 : ((orderedEdges code1654) == edges1654) = true := Eq.refl true

private theorem adjRaw1654 : ((predecessorsFrom code1654 vertices1654 edges1654).toList == adj1654.toList) = true := Eq.refl true

private theorem adjChecked1654 : (letI := codeOrder code1654; indexedPredecessors code1654.graph) = adj1654 := by
  rw [← predecessorsFrom_eq, verticesChecked1654, beq_iff_eq.mp edgesChecked1654]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1654)

private theorem serial1654 : serialCode code1654 = [18, 289, 305, 561, 566] := Eq.refl [18, 289, 305, 561, 566]

private theorem decoded1654 : decodeKey 4 [18, 289, 305, 561, 566] = some code1654 := by
  rw [← serial1654]
  exact decodeKey_serial code1654 (by decide) (by decide +kernel)

private def code1655 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 2, 5].get⟩

private def adj1655 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 10], [2, 4], [7, 9, 14], [2, 6], [4, 9], [6, 8], [4, 11], [10, 12], [11, 13], [12, 14], [6, 13]]

private def witness1655 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1655 : Vector Nat 15 := #v[0, 26, 78, 48, 54, 41, 54, 41, 14, 14, 30, 19, 14, 19, 30]

private theorem bfs1655 : bfsCheck 15 (adjData adj1655) (witnessData witness1655) = true := Eq.refl true

private theorem scores1655 : scoresCheck 15 2 (witnessData witness1655) scaled1655.toList = true := Eq.refl true

private theorem margin1655 : marginCheck 15 (adjData adj1655) scaled1655.toList = true := Eq.refl true

private def vertices1655 : Vector code1655.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1655.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1655.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1655.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1655.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1655.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1655.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1655.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1655.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1655.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1655.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1655.extra 4))⟩]

private def edges1655 : List (code1655.Vertex × code1655.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1655.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1655.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1655.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1655.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1655.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1655.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1655.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1655.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1655.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1655.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1655.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1655.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1655.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1655.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1655.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1655.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1655.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1655.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1655.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1655.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1655.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1655.extra 4))⟩, Sum.inl 3)]

private theorem increasing1655 : MostafaCompact.increasing (vertices1655.toList.map (vertexKey code1655)) = true := Eq.refl true

private theorem verticesChecked1655 : (letI := codeOrder code1655; vertexVector code1655.Vertex) = vertices1655 :=
  vertexVector_of_increasing code1655 vertices1655 increasing1655

private theorem edgesChecked1655 : ((orderedEdges code1655) == edges1655) = true := Eq.refl true

private theorem adjRaw1655 : ((predecessorsFrom code1655 vertices1655 edges1655).toList == adj1655.toList) = true := Eq.refl true

private theorem adjChecked1655 : (letI := codeOrder code1655; indexedPredecessors code1655.graph) = adj1655 := by
  rw [← predecessorsFrom_eq, verticesChecked1655, beq_iff_eq.mp edgesChecked1655]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1655)

private theorem serial1655 : serialCode code1655 = [18, 289, 305, 562, 565] := Eq.refl [18, 289, 305, 562, 565]

private theorem decoded1655 : decodeKey 4 [18, 289, 305, 562, 565] = some code1655 := by
  rw [← serial1655]
  exact decodeKey_serial code1655 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1644).take 12 = [[18, 288, 308, 561, 564], [18, 288, 308, 562, 563], [18, 288, 309, 560, 564], [18, 288, 309, 561, 563], [18, 288, 309, 562, 562], [18, 288, 310, 560, 563], [18, 288, 310, 561, 562], [18, 288, 311, 560, 562], [18, 288, 311, 561, 561], [18, 289, 305, 560, 567], [18, 289, 305, 561, 566], [18, 289, 305, 562, 565]] :=
  Eq.refl [[18, 288, 308, 561, 564], [18, 288, 308, 562, 563], [18, 288, 309, 560, 564], [18, 288, 309, 561, 563], [18, 288, 309, 562, 562], [18, 288, 310, 560, 563], [18, 288, 310, 561, 562], [18, 288, 311, 560, 562], [18, 288, 311, 561, 561], [18, 289, 305, 560, 567], [18, 289, 305, 561, 566], [18, 289, 305, 562, 565]]

theorem slice1644 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1644 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1644 (MostafaFinal.strict_of_compact code1644 adj1644 witness1644
    scaled1644 2 adjChecked1644.symm bfs1644 scores1644 margin1644)
  (scoresOn_cons decoded1645 (MostafaFinal.strict_of_compact code1645 adj1645 witness1645
    scaled1645 2 adjChecked1645.symm bfs1645 scores1645 margin1645)
  (scoresOn_cons decoded1646 (MostafaFinal.strict_of_compact code1646 adj1646 witness1646
    scaled1646 6 adjChecked1646.symm bfs1646 scores1646 margin1646)
  (scoresOn_cons decoded1647 (MostafaFinal.strict_of_compact code1647 adj1647 witness1647
    scaled1647 2 adjChecked1647.symm bfs1647 scores1647 margin1647)
  (scoresOn_cons decoded1648 (MostafaFinal.strict_of_compact code1648 adj1648 witness1648
    scaled1648 6 adjChecked1648.symm bfs1648 scores1648 margin1648)
  (scoresOn_cons decoded1649 (MostafaFinal.strict_of_compact code1649 adj1649 witness1649
    scaled1649 2 adjChecked1649.symm bfs1649 scores1649 margin1649)
  (scoresOn_cons decoded1650 (MostafaFinal.strict_of_compact code1650 adj1650 witness1650
    scaled1650 2 adjChecked1650.symm bfs1650 scores1650 margin1650)
  (scoresOn_cons decoded1651 (MostafaFinal.strict_of_compact code1651 adj1651 witness1651
    scaled1651 6 adjChecked1651.symm bfs1651 scores1651 margin1651)
  (scoresOn_cons decoded1652 (MostafaFinal.strict_of_compact code1652 adj1652 witness1652
    scaled1652 2 adjChecked1652.symm bfs1652 scores1652 margin1652)
  (scoresOn_cons decoded1653 (MostafaFinal.strict_of_compact code1653 adj1653 witness1653
    scaled1653 2 adjChecked1653.symm bfs1653 scores1653 margin1653)
  (scoresOn_cons decoded1654 (MostafaFinal.strict_of_compact code1654 adj1654 witness1654
    scaled1654 2 adjChecked1654.symm bfs1654 scores1654 margin1654)
  (scoresOn_cons decoded1655 (MostafaFinal.strict_of_compact code1655 adj1655 witness1655
    scaled1655 2 adjChecked1655.symm bfs1655 scores1655 margin1655)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1644N12
