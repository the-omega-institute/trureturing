/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1716N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1716 through 1727. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1716N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1716 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 3, 1, 3].get⟩

private def adj1716 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 11, 12], [2, 4], [10, 11, 14], [2, 3], [2, 9], [8, 10], [6, 9], [4, 6], [4, 13], [12, 14], [6, 13]]

private def witness1716 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (8, 2), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (7, 1), (8, 1), (9, 3)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 3)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (6, 2), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 3)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (0, 1), (5, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 2), (4, 1), (4, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 3), (8, 3), (5, 3), (7, 3), (3, 2), (4, 2), (1, 1), (6, 3), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1716 : Vector Nat 15 := #v[0, 78, 278, 144, 189, 178, 105, 198, 99, 82, 74, 63, 64, 30, 32]

private theorem bfs1716 : bfsCheck 15 (adjData adj1716) (witnessData witness1716) = true := Eq.refl true

private theorem scores1716 : scoresCheck 15 6 (witnessData witness1716) scaled1716.toList = true := Eq.refl true

private theorem margin1716 : marginCheck 15 (adjData adj1716) scaled1716.toList = true := Eq.refl true

private def vertices1716 : Vector code1716.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1716.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1716.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1716.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1716.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1716.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1716.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1716.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1716.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1716.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1716.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1716.extra 4))⟩]

private def edges1716 : List (code1716.Vertex × code1716.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1716.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1716.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1716.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1716.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1716.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1716.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1716.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1716.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1716.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1716.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1716.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1716.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1716.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1716.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1716.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1716.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1716.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1716.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1716.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1716.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1716.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1716.extra 4))⟩, Sum.inl 3)]

private theorem increasing1716 : MostafaCompact.increasing (vertices1716.toList.map (vertexKey code1716)) = true := Eq.refl true

private theorem verticesChecked1716 : (letI := codeOrder code1716; vertexVector code1716.Vertex) = vertices1716 :=
  vertexVector_of_increasing code1716 vertices1716 increasing1716

private theorem edgesChecked1716 : ((orderedEdges code1716) == edges1716) = true := Eq.refl true

private theorem adjRaw1716 : ((predecessorsFrom code1716 vertices1716 edges1716).toList == adj1716.toList) = true := Eq.refl true

private theorem adjChecked1716 : (letI := codeOrder code1716; indexedPredecessors code1716.graph) = adj1716 := by
  rw [← predecessorsFrom_eq, verticesChecked1716, beq_iff_eq.mp edgesChecked1716]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1716)

private theorem serial1716 : serialCode code1716 = [19, 289, 307, 561, 563] := Eq.refl [19, 289, 307, 561, 563]

private theorem decoded1716 : decodeKey 4 [19, 289, 307, 561, 563] = some code1716 := by
  rw [← serial1716]
  exact decodeKey_serial code1716 (by decide) (by decide +kernel)

private def code1717 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 3, 2, 2].get⟩

private def adj1717 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 11, 13], [2, 4], [10, 12, 14], [2, 3], [2, 9], [8, 10], [6, 9], [4, 12], [6, 11], [4, 14], [6, 13]]

private def witness1717 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (8, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (6, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (6, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 2), (4, 2), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1717 : Vector Nat 15 := #v[0, 26, 94, 48, 58, 58, 26, 66, 36, 30, 26, 18, 10, 18, 10]

private theorem bfs1717 : bfsCheck 15 (adjData adj1717) (witnessData witness1717) = true := Eq.refl true

private theorem scores1717 : scoresCheck 15 2 (witnessData witness1717) scaled1717.toList = true := Eq.refl true

private theorem margin1717 : marginCheck 15 (adjData adj1717) scaled1717.toList = true := Eq.refl true

private def vertices1717 : Vector code1717.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1717.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1717.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1717.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1717.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1717.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1717.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1717.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1717.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1717.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1717.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1717.extra 4))⟩]

private def edges1717 : List (code1717.Vertex × code1717.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1717.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1717.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1717.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1717.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1717.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1717.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1717.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1717.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1717.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1717.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1717.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1717.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1717.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1717.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1717.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1717.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1717.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1717.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1717.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1717.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1717.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1717.extra 4))⟩, Sum.inl 3)]

private theorem increasing1717 : MostafaCompact.increasing (vertices1717.toList.map (vertexKey code1717)) = true := Eq.refl true

private theorem verticesChecked1717 : (letI := codeOrder code1717; vertexVector code1717.Vertex) = vertices1717 :=
  vertexVector_of_increasing code1717 vertices1717 increasing1717

private theorem edgesChecked1717 : ((orderedEdges code1717) == edges1717) = true := Eq.refl true

private theorem adjRaw1717 : ((predecessorsFrom code1717 vertices1717 edges1717).toList == adj1717.toList) = true := Eq.refl true

private theorem adjChecked1717 : (letI := codeOrder code1717; indexedPredecessors code1717.graph) = adj1717 := by
  rw [← predecessorsFrom_eq, verticesChecked1717, beq_iff_eq.mp edgesChecked1717]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1717)

private theorem serial1717 : serialCode code1717 = [19, 289, 307, 562, 562] := Eq.refl [19, 289, 307, 562, 562]

private theorem decoded1717 : decodeKey 4 [19, 289, 307, 562, 562] = some code1717 := by
  rw [← serial1717]
  exact decodeKey_serial code1717 (by decide) (by decide +kernel)

private def code1718 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 4, 0, 3].get⟩

private def adj1718 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 12], [2, 4], [4, 11, 14], [2, 3], [2, 9], [8, 10], [9, 11], [6, 10], [4, 13], [12, 14], [6, 13]]

private def witness1718 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1718 : Vector Nat 15 := #v[0, 26, 95, 48, 70, 65, 46, 66, 30, 22, 19, 21, 16, 2, 8]

private theorem bfs1718 : bfsCheck 15 (adjData adj1718) (witnessData witness1718) = true := Eq.refl true

private theorem scores1718 : scoresCheck 15 2 (witnessData witness1718) scaled1718.toList = true := Eq.refl true

private theorem margin1718 : marginCheck 15 (adjData adj1718) scaled1718.toList = true := Eq.refl true

private def vertices1718 : Vector code1718.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1718.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1718.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1718.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1718.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1718.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1718.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1718.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1718.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1718.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1718.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1718.extra 4))⟩]

private def edges1718 : List (code1718.Vertex × code1718.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1718.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1718.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1718.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1718.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1718.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1718.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1718.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1718.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1718.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1718.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1718.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1718.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1718.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1718.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1718.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1718.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1718.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1718.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1718.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1718.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1718.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1718.extra 4))⟩, Sum.inl 3)]

private theorem increasing1718 : MostafaCompact.increasing (vertices1718.toList.map (vertexKey code1718)) = true := Eq.refl true

private theorem verticesChecked1718 : (letI := codeOrder code1718; vertexVector code1718.Vertex) = vertices1718 :=
  vertexVector_of_increasing code1718 vertices1718 increasing1718

private theorem edgesChecked1718 : ((orderedEdges code1718) == edges1718) = true := Eq.refl true

private theorem adjRaw1718 : ((predecessorsFrom code1718 vertices1718 edges1718).toList == adj1718.toList) = true := Eq.refl true

private theorem adjChecked1718 : (letI := codeOrder code1718; indexedPredecessors code1718.graph) = adj1718 := by
  rw [← predecessorsFrom_eq, verticesChecked1718, beq_iff_eq.mp edgesChecked1718]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1718)

private theorem serial1718 : serialCode code1718 = [19, 289, 308, 560, 563] := Eq.refl [19, 289, 308, 560, 563]

private theorem decoded1718 : decodeKey 4 [19, 289, 308, 560, 563] = some code1718 := by
  rw [← serial1718]
  exact decodeKey_serial code1718 (by decide) (by decide +kernel)

private def code1719 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 4, 1, 2].get⟩

private def adj1719 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 12, 13], [2, 4], [11, 12, 14], [2, 3], [2, 9], [8, 10], [9, 11], [6, 10], [4, 6], [4, 14], [6, 13]]

private def witness1719 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (8, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (7, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (6, 1), (6, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (6, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1719 : Vector Nat 15 := #v[0, 26, 96, 48, 58, 60, 26, 66, 37, 29, 24, 20, 20, 15, 7]

private theorem bfs1719 : bfsCheck 15 (adjData adj1719) (witnessData witness1719) = true := Eq.refl true

private theorem scores1719 : scoresCheck 15 2 (witnessData witness1719) scaled1719.toList = true := Eq.refl true

private theorem margin1719 : marginCheck 15 (adjData adj1719) scaled1719.toList = true := Eq.refl true

private def vertices1719 : Vector code1719.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1719.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1719.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1719.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1719.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1719.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1719.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1719.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1719.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1719.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1719.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1719.extra 4))⟩]

private def edges1719 : List (code1719.Vertex × code1719.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1719.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1719.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1719.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1719.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1719.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1719.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1719.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1719.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1719.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1719.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1719.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1719.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1719.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1719.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1719.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1719.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1719.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1719.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1719.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1719.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1719.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1719.extra 4))⟩, Sum.inl 3)]

private theorem increasing1719 : MostafaCompact.increasing (vertices1719.toList.map (vertexKey code1719)) = true := Eq.refl true

private theorem verticesChecked1719 : (letI := codeOrder code1719; vertexVector code1719.Vertex) = vertices1719 :=
  vertexVector_of_increasing code1719 vertices1719 increasing1719

private theorem edgesChecked1719 : ((orderedEdges code1719) == edges1719) = true := Eq.refl true

private theorem adjRaw1719 : ((predecessorsFrom code1719 vertices1719 edges1719).toList == adj1719.toList) = true := Eq.refl true

private theorem adjChecked1719 : (letI := codeOrder code1719; indexedPredecessors code1719.graph) = adj1719 := by
  rw [← predecessorsFrom_eq, verticesChecked1719, beq_iff_eq.mp edgesChecked1719]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1719)

private theorem serial1719 : serialCode code1719 = [19, 289, 308, 561, 562] := Eq.refl [19, 289, 308, 561, 562]

private theorem decoded1719 : decodeKey 4 [19, 289, 308, 561, 562] = some code1719 := by
  rw [← serial1719]
  exact decodeKey_serial code1719 (by decide) (by decide +kernel)

private def code1720 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 5, 0, 2].get⟩

private def adj1720 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 13], [2, 4], [4, 12, 14], [2, 3], [2, 9], [8, 10], [9, 11], [10, 12], [6, 11], [4, 14], [6, 13]]

private def witness1720 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 2), (4, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (3, 2), (1, 1), (5, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1720 : Vector Nat 15 := #v[0, 26, 98, 48, 62, 62, 42, 66, 38, 28, 22, 18, 22, 8, 4]

private theorem bfs1720 : bfsCheck 15 (adjData adj1720) (witnessData witness1720) = true := Eq.refl true

private theorem scores1720 : scoresCheck 15 2 (witnessData witness1720) scaled1720.toList = true := Eq.refl true

private theorem margin1720 : marginCheck 15 (adjData adj1720) scaled1720.toList = true := Eq.refl true

private def vertices1720 : Vector code1720.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1720.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1720.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1720.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1720.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1720.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1720.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1720.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1720.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1720.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1720.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1720.extra 4))⟩]

private def edges1720 : List (code1720.Vertex × code1720.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1720.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1720.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1720.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1720.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1720.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1720.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1720.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1720.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1720.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1720.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1720.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1720.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1720.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1720.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1720.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1720.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1720.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1720.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1720.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1720.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1720.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1720.extra 4))⟩, Sum.inl 3)]

private theorem increasing1720 : MostafaCompact.increasing (vertices1720.toList.map (vertexKey code1720)) = true := Eq.refl true

private theorem verticesChecked1720 : (letI := codeOrder code1720; vertexVector code1720.Vertex) = vertices1720 :=
  vertexVector_of_increasing code1720 vertices1720 increasing1720

private theorem edgesChecked1720 : ((orderedEdges code1720) == edges1720) = true := Eq.refl true

private theorem adjRaw1720 : ((predecessorsFrom code1720 vertices1720 edges1720).toList == adj1720.toList) = true := Eq.refl true

private theorem adjChecked1720 : (letI := codeOrder code1720; indexedPredecessors code1720.graph) = adj1720 := by
  rw [← predecessorsFrom_eq, verticesChecked1720, beq_iff_eq.mp edgesChecked1720]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1720)

private theorem serial1720 : serialCode code1720 = [19, 289, 309, 560, 562] := Eq.refl [19, 289, 309, 560, 562]

private theorem decoded1720 : decodeKey 4 [19, 289, 309, 560, 562] = some code1720 := by
  rw [← serial1720]
  exact decodeKey_serial code1720 (by decide) (by decide +kernel)

private def code1721 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 5, 1, 1].get⟩

private def adj1721 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 12, 14], [2, 4], [12, 13, 14], [2, 3], [2, 9], [8, 10], [9, 11], [10, 13], [4, 6], [6, 11], [4, 6]]

private def witness1721 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (8, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (7, 1), (9, 3), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (6, 1), (8, 3), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 3), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (6, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (7, 3), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (2, 1), (4, 2), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (3, 2), (0, 1), (5, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 3), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 3), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (5, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (5, 3), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 2), (5, 3), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(9, 3), (8, 3), (5, 3), (7, 3), (3, 2), (4, 2), (1, 1), (6, 3), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1721 : Vector Nat 15 := #v[0, 78, 296, 144, 163, 176, 91, 198, 128, 100, 80, 64, 46, 64, 46]

private theorem bfs1721 : bfsCheck 15 (adjData adj1721) (witnessData witness1721) = true := Eq.refl true

private theorem scores1721 : scoresCheck 15 6 (witnessData witness1721) scaled1721.toList = true := Eq.refl true

private theorem margin1721 : marginCheck 15 (adjData adj1721) scaled1721.toList = true := Eq.refl true

private def vertices1721 : Vector code1721.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1721.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1721.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1721.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1721.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1721.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1721.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1721.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1721.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1721.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1721.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1721.extra 4))⟩]

private def edges1721 : List (code1721.Vertex × code1721.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1721.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1721.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1721.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1721.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1721.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1721.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1721.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1721.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1721.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1721.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1721.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1721.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1721.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1721.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1721.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1721.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1721.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1721.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1721.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1721.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1721.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1721.extra 4))⟩, Sum.inl 3)]

private theorem increasing1721 : MostafaCompact.increasing (vertices1721.toList.map (vertexKey code1721)) = true := Eq.refl true

private theorem verticesChecked1721 : (letI := codeOrder code1721; vertexVector code1721.Vertex) = vertices1721 :=
  vertexVector_of_increasing code1721 vertices1721 increasing1721

private theorem edgesChecked1721 : ((orderedEdges code1721) == edges1721) = true := Eq.refl true

private theorem adjRaw1721 : ((predecessorsFrom code1721 vertices1721 edges1721).toList == adj1721.toList) = true := Eq.refl true

private theorem adjChecked1721 : (letI := codeOrder code1721; indexedPredecessors code1721.graph) = adj1721 := by
  rw [← predecessorsFrom_eq, verticesChecked1721, beq_iff_eq.mp edgesChecked1721]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1721)

private theorem serial1721 : serialCode code1721 = [19, 289, 309, 561, 561] := Eq.refl [19, 289, 309, 561, 561]

private theorem decoded1721 : decodeKey 4 [19, 289, 309, 561, 561] = some code1721 := by
  rw [← serial1721]
  exact decodeKey_serial code1721 (by decide) (by decide +kernel)

private def code1722 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 2, 0, 4].get⟩

private def adj1722 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [6, 7, 11], [2, 7], [4, 10, 14], [4, 5], [2, 3], [2, 10], [6, 9], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1722 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (7, 1), (6, 1), (3, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (6, 1), (5, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (2, 1), (4, 1), (3, 2), (3, 1), (6, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 2), (5, 2), (2, 1), (4, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1722 : Vector Nat 15 := #v[0, 26, 86, 48, 52, 42, 52, 42, 66, 42, 42, 22, 6, 6, 22]

private theorem bfs1722 : bfsCheck 15 (adjData adj1722) (witnessData witness1722) = true := Eq.refl true

private theorem scores1722 : scoresCheck 15 2 (witnessData witness1722) scaled1722.toList = true := Eq.refl true

private theorem margin1722 : marginCheck 15 (adjData adj1722) scaled1722.toList = true := Eq.refl true

private def vertices1722 : Vector code1722.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1722.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1722.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1722.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1722.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1722.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1722.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1722.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1722.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1722.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1722.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1722.extra 4))⟩]

private def edges1722 : List (code1722.Vertex × code1722.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1722.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1722.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1722.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1722.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1722.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1722.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1722.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1722.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1722.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1722.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1722.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1722.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1722.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1722.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1722.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1722.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1722.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1722.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1722.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1722.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1722.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1722.extra 4))⟩, Sum.inl 3)]

private theorem increasing1722 : MostafaCompact.increasing (vertices1722.toList.map (vertexKey code1722)) = true := Eq.refl true

private theorem verticesChecked1722 : (letI := codeOrder code1722; vertexVector code1722.Vertex) = vertices1722 :=
  vertexVector_of_increasing code1722 vertices1722 increasing1722

private theorem edgesChecked1722 : ((orderedEdges code1722) == edges1722) = true := Eq.refl true

private theorem adjRaw1722 : ((predecessorsFrom code1722 vertices1722 edges1722).toList == adj1722.toList) = true := Eq.refl true

private theorem adjChecked1722 : (letI := codeOrder code1722; indexedPredecessors code1722.graph) = adj1722 := by
  rw [← predecessorsFrom_eq, verticesChecked1722, beq_iff_eq.mp edgesChecked1722]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1722)

private theorem serial1722 : serialCode code1722 = [19, 290, 306, 560, 564] := Eq.refl [19, 290, 306, 560, 564]

private theorem decoded1722 : decodeKey 4 [19, 290, 306, 560, 564] = some code1722 := by
  rw [← serial1722]
  exact decodeKey_serial code1722 (by decide) (by decide +kernel)

private def code1723 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 2, 1, 3].get⟩

private def adj1723 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [7, 11, 12], [2, 7], [10, 11, 14], [4, 5], [2, 3], [2, 10], [6, 9], [4, 6], [4, 13], [12, 14], [6, 13]]

private def witness1723 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (7, 1), (6, 1), (3, 1), (5, 1), (6, 1), (8, 2), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (6, 1), (5, 1), (2, 1), (4, 1), (5, 1), (7, 2), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 2), (0, 1), (3, 1), (4, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 1), (4, 1), (2, 1), (3, 1), (6, 2), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 2), (5, 3), (1, 1), (4, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1723 : Vector Nat 15 := #v[0, 78, 271, 144, 137, 134, 137, 126, 198, 134, 126, 43, 44, 22, 44]

private theorem bfs1723 : bfsCheck 15 (adjData adj1723) (witnessData witness1723) = true := Eq.refl true

private theorem scores1723 : scoresCheck 15 6 (witnessData witness1723) scaled1723.toList = true := Eq.refl true

private theorem margin1723 : marginCheck 15 (adjData adj1723) scaled1723.toList = true := Eq.refl true

private def vertices1723 : Vector code1723.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1723.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1723.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1723.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1723.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1723.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1723.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1723.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1723.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1723.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1723.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1723.extra 4))⟩]

private def edges1723 : List (code1723.Vertex × code1723.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1723.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1723.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1723.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1723.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1723.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1723.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1723.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1723.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1723.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1723.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1723.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1723.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1723.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1723.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1723.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1723.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1723.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1723.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1723.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1723.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1723.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1723.extra 4))⟩, Sum.inl 3)]

private theorem increasing1723 : MostafaCompact.increasing (vertices1723.toList.map (vertexKey code1723)) = true := Eq.refl true

private theorem verticesChecked1723 : (letI := codeOrder code1723; vertexVector code1723.Vertex) = vertices1723 :=
  vertexVector_of_increasing code1723 vertices1723 increasing1723

private theorem edgesChecked1723 : ((orderedEdges code1723) == edges1723) = true := Eq.refl true

private theorem adjRaw1723 : ((predecessorsFrom code1723 vertices1723 edges1723).toList == adj1723.toList) = true := Eq.refl true

private theorem adjChecked1723 : (letI := codeOrder code1723; indexedPredecessors code1723.graph) = adj1723 := by
  rw [← predecessorsFrom_eq, verticesChecked1723, beq_iff_eq.mp edgesChecked1723]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1723)

private theorem serial1723 : serialCode code1723 = [19, 290, 306, 561, 563] := Eq.refl [19, 290, 306, 561, 563]

private theorem decoded1723 : decodeKey 4 [19, 290, 306, 561, 563] = some code1723 := by
  rw [← serial1723]
  exact decodeKey_serial code1723 (by decide) (by decide +kernel)

private def code1724 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 2, 2, 2].get⟩

private def adj1724 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [7, 11, 13], [2, 7], [10, 12, 14], [4, 5], [2, 3], [2, 10], [6, 9], [4, 12], [6, 11], [4, 14], [6, 13]]

private def witness1724 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (7, 1), (6, 1), (3, 1), (5, 1), (6, 1), (8, 1), (8, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (6, 1), (5, 1), (2, 1), (4, 1), (5, 1), (7, 1), (7, 1), (7, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (4, 1), (0, 1), (4, 2), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (4, 2), (0, 1), (3, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1724 : Vector Nat 15 := #v[0, 26, 92, 48, 42, 46, 42, 42, 66, 46, 42, 10, 10, 10, 10]

private theorem bfs1724 : bfsCheck 15 (adjData adj1724) (witnessData witness1724) = true := Eq.refl true

private theorem scores1724 : scoresCheck 15 2 (witnessData witness1724) scaled1724.toList = true := Eq.refl true

private theorem margin1724 : marginCheck 15 (adjData adj1724) scaled1724.toList = true := Eq.refl true

private def vertices1724 : Vector code1724.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1724.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1724.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1724.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1724.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1724.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1724.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1724.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1724.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1724.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1724.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1724.extra 4))⟩]

private def edges1724 : List (code1724.Vertex × code1724.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1724.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1724.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1724.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1724.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1724.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1724.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1724.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1724.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1724.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1724.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1724.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1724.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1724.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1724.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1724.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1724.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1724.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1724.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1724.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1724.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1724.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1724.extra 4))⟩, Sum.inl 3)]

private theorem increasing1724 : MostafaCompact.increasing (vertices1724.toList.map (vertexKey code1724)) = true := Eq.refl true

private theorem verticesChecked1724 : (letI := codeOrder code1724; vertexVector code1724.Vertex) = vertices1724 :=
  vertexVector_of_increasing code1724 vertices1724 increasing1724

private theorem edgesChecked1724 : ((orderedEdges code1724) == edges1724) = true := Eq.refl true

private theorem adjRaw1724 : ((predecessorsFrom code1724 vertices1724 edges1724).toList == adj1724.toList) = true := Eq.refl true

private theorem adjChecked1724 : (letI := codeOrder code1724; indexedPredecessors code1724.graph) = adj1724 := by
  rw [← predecessorsFrom_eq, verticesChecked1724, beq_iff_eq.mp edgesChecked1724]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1724)

private theorem serial1724 : serialCode code1724 = [19, 290, 306, 562, 562] := Eq.refl [19, 290, 306, 562, 562]

private theorem decoded1724 : decodeKey 4 [19, 290, 306, 562, 562] = some code1724 := by
  rw [← serial1724]
  exact decodeKey_serial code1724 (by decide) (by decide +kernel)

private def code1725 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 3, 0, 3].get⟩

private def adj1725 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [6, 7, 12], [2, 7], [4, 11, 14], [4, 5], [2, 3], [2, 10], [9, 11], [6, 10], [4, 13], [12, 14], [6, 13]]

private def witness1725 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (8, 2), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (7, 2), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (6, 2), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 2), (1, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (2, 1), (4, 1), (2, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1725 : Vector Nat 15 := #v[0, 26, 90, 48, 58, 55, 42, 53, 66, 34, 31, 29, 16, 2, 8]

private theorem bfs1725 : bfsCheck 15 (adjData adj1725) (witnessData witness1725) = true := Eq.refl true

private theorem scores1725 : scoresCheck 15 2 (witnessData witness1725) scaled1725.toList = true := Eq.refl true

private theorem margin1725 : marginCheck 15 (adjData adj1725) scaled1725.toList = true := Eq.refl true

private def vertices1725 : Vector code1725.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1725.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1725.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1725.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1725.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1725.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1725.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1725.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1725.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1725.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1725.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1725.extra 4))⟩]

private def edges1725 : List (code1725.Vertex × code1725.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1725.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1725.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1725.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1725.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1725.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1725.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1725.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1725.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1725.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1725.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1725.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1725.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1725.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1725.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1725.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1725.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1725.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1725.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1725.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1725.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1725.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1725.extra 4))⟩, Sum.inl 3)]

private theorem increasing1725 : MostafaCompact.increasing (vertices1725.toList.map (vertexKey code1725)) = true := Eq.refl true

private theorem verticesChecked1725 : (letI := codeOrder code1725; vertexVector code1725.Vertex) = vertices1725 :=
  vertexVector_of_increasing code1725 vertices1725 increasing1725

private theorem edgesChecked1725 : ((orderedEdges code1725) == edges1725) = true := Eq.refl true

private theorem adjRaw1725 : ((predecessorsFrom code1725 vertices1725 edges1725).toList == adj1725.toList) = true := Eq.refl true

private theorem adjChecked1725 : (letI := codeOrder code1725; indexedPredecessors code1725.graph) = adj1725 := by
  rw [← predecessorsFrom_eq, verticesChecked1725, beq_iff_eq.mp edgesChecked1725]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1725)

private theorem serial1725 : serialCode code1725 = [19, 290, 307, 560, 563] := Eq.refl [19, 290, 307, 560, 563]

private theorem decoded1725 : decodeKey 4 [19, 290, 307, 560, 563] = some code1725 := by
  rw [← serial1725]
  exact decodeKey_serial code1725 (by decide) (by decide +kernel)

private def code1726 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 3, 1, 2].get⟩

private def adj1726 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [7, 12, 13], [2, 7], [11, 12, 14], [4, 5], [2, 3], [2, 10], [9, 11], [6, 10], [4, 6], [4, 14], [6, 13]]

private def witness1726 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (8, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (7, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (6, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 1), (1, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1726 : Vector Nat 15 := #v[0, 26, 93, 48, 46, 52, 30, 48, 66, 41, 36, 32, 12, 11, 7]

private theorem bfs1726 : bfsCheck 15 (adjData adj1726) (witnessData witness1726) = true := Eq.refl true

private theorem scores1726 : scoresCheck 15 2 (witnessData witness1726) scaled1726.toList = true := Eq.refl true

private theorem margin1726 : marginCheck 15 (adjData adj1726) scaled1726.toList = true := Eq.refl true

private def vertices1726 : Vector code1726.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1726.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1726.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1726.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1726.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1726.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1726.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1726.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1726.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1726.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1726.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1726.extra 4))⟩]

private def edges1726 : List (code1726.Vertex × code1726.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1726.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1726.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1726.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1726.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1726.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1726.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1726.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1726.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1726.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1726.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1726.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1726.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1726.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1726.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1726.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1726.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1726.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1726.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1726.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1726.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1726.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1726.extra 4))⟩, Sum.inl 3)]

private theorem increasing1726 : MostafaCompact.increasing (vertices1726.toList.map (vertexKey code1726)) = true := Eq.refl true

private theorem verticesChecked1726 : (letI := codeOrder code1726; vertexVector code1726.Vertex) = vertices1726 :=
  vertexVector_of_increasing code1726 vertices1726 increasing1726

private theorem edgesChecked1726 : ((orderedEdges code1726) == edges1726) = true := Eq.refl true

private theorem adjRaw1726 : ((predecessorsFrom code1726 vertices1726 edges1726).toList == adj1726.toList) = true := Eq.refl true

private theorem adjChecked1726 : (letI := codeOrder code1726; indexedPredecessors code1726.graph) = adj1726 := by
  rw [← predecessorsFrom_eq, verticesChecked1726, beq_iff_eq.mp edgesChecked1726]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1726)

private theorem serial1726 : serialCode code1726 = [19, 290, 307, 561, 562] := Eq.refl [19, 290, 307, 561, 562]

private theorem decoded1726 : decodeKey 4 [19, 290, 307, 561, 562] = some code1726 := by
  rw [← serial1726]
  exact decodeKey_serial code1726 (by decide) (by decide +kernel)

private def code1727 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 4, 0, 2].get⟩

private def adj1727 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [6, 7, 13], [2, 7], [4, 12, 14], [4, 5], [2, 3], [2, 10], [9, 11], [10, 12], [6, 11], [4, 14], [6, 13]]

private def witness1727 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (8, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (7, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (6, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (5, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 2), (4, 2), (1, 1), (3, 2), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1727 : Vector Nat 15 := #v[0, 26, 94, 48, 54, 58, 34, 54, 66, 36, 30, 26, 22, 8, 4]

private theorem bfs1727 : bfsCheck 15 (adjData adj1727) (witnessData witness1727) = true := Eq.refl true

private theorem scores1727 : scoresCheck 15 2 (witnessData witness1727) scaled1727.toList = true := Eq.refl true

private theorem margin1727 : marginCheck 15 (adjData adj1727) scaled1727.toList = true := Eq.refl true

private def vertices1727 : Vector code1727.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1727.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1727.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1727.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1727.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1727.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1727.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1727.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1727.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1727.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1727.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1727.extra 4))⟩]

private def edges1727 : List (code1727.Vertex × code1727.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1727.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1727.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1727.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1727.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1727.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1727.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1727.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1727.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1727.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1727.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1727.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1727.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1727.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1727.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1727.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1727.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1727.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1727.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1727.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1727.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1727.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1727.extra 4))⟩, Sum.inl 3)]

private theorem increasing1727 : MostafaCompact.increasing (vertices1727.toList.map (vertexKey code1727)) = true := Eq.refl true

private theorem verticesChecked1727 : (letI := codeOrder code1727; vertexVector code1727.Vertex) = vertices1727 :=
  vertexVector_of_increasing code1727 vertices1727 increasing1727

private theorem edgesChecked1727 : ((orderedEdges code1727) == edges1727) = true := Eq.refl true

private theorem adjRaw1727 : ((predecessorsFrom code1727 vertices1727 edges1727).toList == adj1727.toList) = true := Eq.refl true

private theorem adjChecked1727 : (letI := codeOrder code1727; indexedPredecessors code1727.graph) = adj1727 := by
  rw [← predecessorsFrom_eq, verticesChecked1727, beq_iff_eq.mp edgesChecked1727]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1727)

private theorem serial1727 : serialCode code1727 = [19, 290, 308, 560, 562] := Eq.refl [19, 290, 308, 560, 562]

private theorem decoded1727 : decodeKey 4 [19, 290, 308, 560, 562] = some code1727 := by
  rw [← serial1727]
  exact decodeKey_serial code1727 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1716).take 12 = [[19, 289, 307, 561, 563], [19, 289, 307, 562, 562], [19, 289, 308, 560, 563], [19, 289, 308, 561, 562], [19, 289, 309, 560, 562], [19, 289, 309, 561, 561], [19, 290, 306, 560, 564], [19, 290, 306, 561, 563], [19, 290, 306, 562, 562], [19, 290, 307, 560, 563], [19, 290, 307, 561, 562], [19, 290, 308, 560, 562]] :=
  Eq.refl [[19, 289, 307, 561, 563], [19, 289, 307, 562, 562], [19, 289, 308, 560, 563], [19, 289, 308, 561, 562], [19, 289, 309, 560, 562], [19, 289, 309, 561, 561], [19, 290, 306, 560, 564], [19, 290, 306, 561, 563], [19, 290, 306, 562, 562], [19, 290, 307, 560, 563], [19, 290, 307, 561, 562], [19, 290, 308, 560, 562]]

theorem slice1716 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1716 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1716 (MostafaFinal.strict_of_compact code1716 adj1716 witness1716
    scaled1716 6 adjChecked1716.symm bfs1716 scores1716 margin1716)
  (scoresOn_cons decoded1717 (MostafaFinal.strict_of_compact code1717 adj1717 witness1717
    scaled1717 2 adjChecked1717.symm bfs1717 scores1717 margin1717)
  (scoresOn_cons decoded1718 (MostafaFinal.strict_of_compact code1718 adj1718 witness1718
    scaled1718 2 adjChecked1718.symm bfs1718 scores1718 margin1718)
  (scoresOn_cons decoded1719 (MostafaFinal.strict_of_compact code1719 adj1719 witness1719
    scaled1719 2 adjChecked1719.symm bfs1719 scores1719 margin1719)
  (scoresOn_cons decoded1720 (MostafaFinal.strict_of_compact code1720 adj1720 witness1720
    scaled1720 2 adjChecked1720.symm bfs1720 scores1720 margin1720)
  (scoresOn_cons decoded1721 (MostafaFinal.strict_of_compact code1721 adj1721 witness1721
    scaled1721 6 adjChecked1721.symm bfs1721 scores1721 margin1721)
  (scoresOn_cons decoded1722 (MostafaFinal.strict_of_compact code1722 adj1722 witness1722
    scaled1722 2 adjChecked1722.symm bfs1722 scores1722 margin1722)
  (scoresOn_cons decoded1723 (MostafaFinal.strict_of_compact code1723 adj1723 witness1723
    scaled1723 6 adjChecked1723.symm bfs1723 scores1723 margin1723)
  (scoresOn_cons decoded1724 (MostafaFinal.strict_of_compact code1724 adj1724 witness1724
    scaled1724 2 adjChecked1724.symm bfs1724 scores1724 margin1724)
  (scoresOn_cons decoded1725 (MostafaFinal.strict_of_compact code1725 adj1725 witness1725
    scaled1725 2 adjChecked1725.symm bfs1725 scores1725 margin1725)
  (scoresOn_cons decoded1726 (MostafaFinal.strict_of_compact code1726 adj1726 witness1726
    scaled1726 2 adjChecked1726.symm bfs1726 scores1726 margin1726)
  (scoresOn_cons decoded1727 (MostafaFinal.strict_of_compact code1727 adj1727 witness1727
    scaled1727 2 adjChecked1727.symm bfs1727 scores1727 margin1727)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1716N12
