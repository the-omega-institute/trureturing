/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1596N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1596 through 1607. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1596N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1596 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 5, 1, 3].get⟩

private def adj1596 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 12], [2, 3], [10, 11, 14], [2, 7], [6, 8], [7, 9], [8, 11], [3, 5], [5, 9], [3, 13], [12, 14], [5, 13]]

private def witness1596 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (7, 2), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 3), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 3), (5, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1596 : Vector Nat 15 := #v[0, 78, 219, 197, 171, 143, 101, 82, 77, 81, 94, 93, 59, 34, 41]

private theorem bfs1596 : bfsCheck 15 (adjData adj1596) (witnessData witness1596) = true := Eq.refl true

private theorem scores1596 : scoresCheck 15 6 (witnessData witness1596) scaled1596.toList = true := Eq.refl true

private theorem margin1596 : marginCheck 15 (adjData adj1596) scaled1596.toList = true := Eq.refl true

private def vertices1596 : Vector code1596.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1596.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1596.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1596.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1596.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1596.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1596.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1596.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1596.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1596.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1596.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1596.extra 4))⟩]

private def edges1596 : List (code1596.Vertex × code1596.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1596.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1596.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1596.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1596.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1596.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1596.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1596.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1596.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1596.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1596.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1596.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1596.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1596.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1596.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1596.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1596.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1596.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1596.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1596.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1596.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1596.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1596.extra 4))⟩, Sum.inl 3)]

private theorem increasing1596 : MostafaCompact.increasing (vertices1596.toList.map (vertexKey code1596)) = true := Eq.refl true

private theorem verticesChecked1596 : (letI := codeOrder code1596; vertexVector code1596.Vertex) = vertices1596 :=
  vertexVector_of_increasing code1596 vertices1596 increasing1596

private theorem edgesChecked1596 : ((orderedEdges code1596) == edges1596) = true := Eq.refl true

private theorem adjRaw1596 : ((predecessorsFrom code1596 vertices1596 edges1596).toList == adj1596.toList) = true := Eq.refl true

private theorem adjChecked1596 : (letI := codeOrder code1596; indexedPredecessors code1596.graph) = adj1596 := by
  rw [← predecessorsFrom_eq, verticesChecked1596, beq_iff_eq.mp edgesChecked1596]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1596)

private theorem serial1596 : serialCode code1596 = [17, 289, 309, 561, 563] := Eq.refl [17, 289, 309, 561, 563]

private theorem decoded1596 : decodeKey 4 [17, 289, 309, 561, 563] = some code1596 := by
  rw [← serial1596]
  exact decodeKey_serial code1596 (by decide) (by decide +kernel)

private def code1597 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 5, 2, 2].get⟩

private def adj1597 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 13], [2, 3], [11, 12, 14], [2, 7], [6, 8], [7, 9], [8, 12], [3, 11], [5, 10], [5, 9], [3, 14], [5, 13]]

private def witness1597 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 2), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 2), (1, 1), (2, 1), (4, 2), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 1), (5, 2), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (3, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (5, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 2), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1597 : Vector Nat 15 := #v[0, 26, 74, 58, 54, 38, 38, 32, 30, 30, 21, 17, 30, 21, 17]

private theorem bfs1597 : bfsCheck 15 (adjData adj1597) (witnessData witness1597) = true := Eq.refl true

private theorem scores1597 : scoresCheck 15 2 (witnessData witness1597) scaled1597.toList = true := Eq.refl true

private theorem margin1597 : marginCheck 15 (adjData adj1597) scaled1597.toList = true := Eq.refl true

private def vertices1597 : Vector code1597.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1597.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1597.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1597.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1597.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1597.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1597.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1597.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1597.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1597.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1597.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1597.extra 4))⟩]

private def edges1597 : List (code1597.Vertex × code1597.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1597.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1597.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1597.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1597.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1597.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1597.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1597.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1597.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1597.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1597.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1597.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1597.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1597.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1597.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1597.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1597.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1597.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1597.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1597.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1597.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1597.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1597.extra 4))⟩, Sum.inl 3)]

private theorem increasing1597 : MostafaCompact.increasing (vertices1597.toList.map (vertexKey code1597)) = true := Eq.refl true

private theorem verticesChecked1597 : (letI := codeOrder code1597; vertexVector code1597.Vertex) = vertices1597 :=
  vertexVector_of_increasing code1597 vertices1597 increasing1597

private theorem edgesChecked1597 : ((orderedEdges code1597) == edges1597) = true := Eq.refl true

private theorem adjRaw1597 : ((predecessorsFrom code1597 vertices1597 edges1597).toList == adj1597.toList) = true := Eq.refl true

private theorem adjChecked1597 : (letI := codeOrder code1597; indexedPredecessors code1597.graph) = adj1597 := by
  rw [← predecessorsFrom_eq, verticesChecked1597, beq_iff_eq.mp edgesChecked1597]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1597)

private theorem serial1597 : serialCode code1597 = [17, 289, 309, 562, 562] := Eq.refl [17, 289, 309, 562, 562]

private theorem decoded1597 : decodeKey 4 [17, 289, 309, 562, 562] = some code1597 := by
  rw [← serial1597]
  exact decodeKey_serial code1597 (by decide) (by decide +kernel)

private def code1598 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 6, 0, 3].get⟩

private def adj1598 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 11], [2, 3], [3, 13, 14], [2, 7], [6, 8], [7, 9], [8, 10], [9, 14], [3, 12], [11, 13], [5, 12], [5, 10]]

private def witness1598 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (6, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1598 : Vector Nat 15 := #v[0, 26, 76, 71, 60, 59, 36, 27, 23, 24, 28, 14, 2, 10, 36]

private theorem bfs1598 : bfsCheck 15 (adjData adj1598) (witnessData witness1598) = true := Eq.refl true

private theorem scores1598 : scoresCheck 15 2 (witnessData witness1598) scaled1598.toList = true := Eq.refl true

private theorem margin1598 : marginCheck 15 (adjData adj1598) scaled1598.toList = true := Eq.refl true

private def vertices1598 : Vector code1598.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1598.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1598.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1598.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1598.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1598.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1598.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1598.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1598.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1598.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1598.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1598.extra 2))⟩]

private def edges1598 : List (code1598.Vertex × code1598.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1598.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1598.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1598.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1598.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1598.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1598.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1598.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1598.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1598.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1598.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1598.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1598.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1598.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1598.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1598.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1598.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1598.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1598.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1598.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1598.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1598.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1598.extra 4))⟩, Sum.inl 3)]

private theorem increasing1598 : MostafaCompact.increasing (vertices1598.toList.map (vertexKey code1598)) = true := Eq.refl true

private theorem verticesChecked1598 : (letI := codeOrder code1598; vertexVector code1598.Vertex) = vertices1598 :=
  vertexVector_of_increasing code1598 vertices1598 increasing1598

private theorem edgesChecked1598 : ((orderedEdges code1598) == edges1598) = true := Eq.refl true

private theorem adjRaw1598 : ((predecessorsFrom code1598 vertices1598 edges1598).toList == adj1598.toList) = true := Eq.refl true

private theorem adjChecked1598 : (letI := codeOrder code1598; indexedPredecessors code1598.graph) = adj1598 := by
  rw [← predecessorsFrom_eq, verticesChecked1598, beq_iff_eq.mp edgesChecked1598]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1598)

private theorem serial1598 : serialCode code1598 = [17, 289, 310, 560, 563] := Eq.refl [17, 289, 310, 560, 563]

private theorem decoded1598 : decodeKey 4 [17, 289, 310, 560, 563] = some code1598 := by
  rw [← serial1598]
  exact decodeKey_serial code1598 (by decide) (by decide +kernel)

private def code1599 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 6, 1, 2].get⟩

private def adj1599 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 12], [2, 3], [10, 13, 14], [2, 7], [6, 8], [7, 9], [8, 11], [3, 5], [9, 14], [3, 13], [5, 12], [5, 11]]

private def witness1599 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (7, 1), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (6, 2), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1599 : Vector Nat 15 := #v[0, 26, 76, 58, 56, 42, 40, 33, 29, 28, 28, 28, 13, 9, 32]

private theorem bfs1599 : bfsCheck 15 (adjData adj1599) (witnessData witness1599) = true := Eq.refl true

private theorem scores1599 : scoresCheck 15 2 (witnessData witness1599) scaled1599.toList = true := Eq.refl true

private theorem margin1599 : marginCheck 15 (adjData adj1599) scaled1599.toList = true := Eq.refl true

private def vertices1599 : Vector code1599.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1599.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1599.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1599.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1599.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1599.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1599.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1599.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1599.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1599.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1599.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1599.extra 2))⟩]

private def edges1599 : List (code1599.Vertex × code1599.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1599.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1599.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1599.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1599.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1599.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1599.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1599.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1599.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1599.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1599.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1599.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1599.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1599.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1599.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1599.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1599.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1599.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1599.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1599.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1599.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1599.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1599.extra 4))⟩, Sum.inl 3)]

private theorem increasing1599 : MostafaCompact.increasing (vertices1599.toList.map (vertexKey code1599)) = true := Eq.refl true

private theorem verticesChecked1599 : (letI := codeOrder code1599; vertexVector code1599.Vertex) = vertices1599 :=
  vertexVector_of_increasing code1599 vertices1599 increasing1599

private theorem edgesChecked1599 : ((orderedEdges code1599) == edges1599) = true := Eq.refl true

private theorem adjRaw1599 : ((predecessorsFrom code1599 vertices1599 edges1599).toList == adj1599.toList) = true := Eq.refl true

private theorem adjChecked1599 : (letI := codeOrder code1599; indexedPredecessors code1599.graph) = adj1599 := by
  rw [← predecessorsFrom_eq, verticesChecked1599, beq_iff_eq.mp edgesChecked1599]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1599)

private theorem serial1599 : serialCode code1599 = [17, 289, 310, 561, 562] := Eq.refl [17, 289, 310, 561, 562]

private theorem decoded1599 : decodeKey 4 [17, 289, 310, 561, 562] = some code1599 := by
  rw [← serial1599]
  exact decodeKey_serial code1599 (by decide) (by decide +kernel)

private def code1600 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 7, 0, 2].get⟩

private def adj1600 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 11], [2, 3], [3, 12, 14], [2, 7], [6, 8], [7, 9], [8, 10], [9, 13], [3, 12], [5, 11], [10, 14], [5, 13]]

private def witness1600 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (6, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 2), (5, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (0, 1), (1, 1), (4, 2), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1600 : Vector Nat 15 := #v[0, 26, 78, 63, 58, 53, 42, 34, 28, 26, 26, 7, 5, 30, 38]

private theorem bfs1600 : bfsCheck 15 (adjData adj1600) (witnessData witness1600) = true := Eq.refl true

private theorem scores1600 : scoresCheck 15 2 (witnessData witness1600) scaled1600.toList = true := Eq.refl true

private theorem margin1600 : marginCheck 15 (adjData adj1600) scaled1600.toList = true := Eq.refl true

private def vertices1600 : Vector code1600.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1600.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1600.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1600.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1600.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1600.extra 2))⟩]

private def edges1600 : List (code1600.Vertex × code1600.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1600.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1600.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1600.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1600.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1600.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1600.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1600.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1600.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1600.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1600.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1600.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1600.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1600.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1600.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1600.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1600.extra 4))⟩, Sum.inl 3)]

private theorem increasing1600 : MostafaCompact.increasing (vertices1600.toList.map (vertexKey code1600)) = true := Eq.refl true

private theorem verticesChecked1600 : (letI := codeOrder code1600; vertexVector code1600.Vertex) = vertices1600 :=
  vertexVector_of_increasing code1600 vertices1600 increasing1600

private theorem edgesChecked1600 : ((orderedEdges code1600) == edges1600) = true := Eq.refl true

private theorem adjRaw1600 : ((predecessorsFrom code1600 vertices1600 edges1600).toList == adj1600.toList) = true := Eq.refl true

private theorem adjChecked1600 : (letI := codeOrder code1600; indexedPredecessors code1600.graph) = adj1600 := by
  rw [← predecessorsFrom_eq, verticesChecked1600, beq_iff_eq.mp edgesChecked1600]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1600)

private theorem serial1600 : serialCode code1600 = [17, 289, 311, 560, 562] := Eq.refl [17, 289, 311, 560, 562]

private theorem decoded1600 : decodeKey 4 [17, 289, 311, 560, 562] = some code1600 := by
  rw [← serial1600]
  exact decodeKey_serial code1600 (by decide) (by decide +kernel)

private def code1601 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 7, 1, 1].get⟩

private def adj1601 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 12], [2, 3], [10, 12, 14], [2, 7], [6, 8], [7, 9], [8, 11], [3, 5], [9, 13], [3, 5], [11, 14], [5, 13]]

private def witness1601 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (7, 1), (5, 1), (8, 3), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (4, 1), (7, 3), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (3, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 3), (1, 1), (5, 2), (1, 1), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (6, 3), (2, 1), (5, 2), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (5, 2), (6, 3), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (6, 3), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 2), (2, 1), (6, 2), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 2), (6, 3), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1)], #v[(8, 3), (7, 3), (6, 3), (4, 2), (5, 2), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1601 : Vector Nat 15 := #v[0, 78, 234, 165, 166, 129, 134, 114, 98, 90, 56, 86, 56, 90, 106]

private theorem bfs1601 : bfsCheck 15 (adjData adj1601) (witnessData witness1601) = true := Eq.refl true

private theorem scores1601 : scoresCheck 15 6 (witnessData witness1601) scaled1601.toList = true := Eq.refl true

private theorem margin1601 : marginCheck 15 (adjData adj1601) scaled1601.toList = true := Eq.refl true

private def vertices1601 : Vector code1601.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1601.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1601.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1601.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1601.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1601.extra 2))⟩]

private def edges1601 : List (code1601.Vertex × code1601.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1601.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1601.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1601.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1601.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1601.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1601.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1601.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1601.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1601.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1601.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1601.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1601.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1601.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1601.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1601.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1601.extra 4))⟩, Sum.inl 3)]

private theorem increasing1601 : MostafaCompact.increasing (vertices1601.toList.map (vertexKey code1601)) = true := Eq.refl true

private theorem verticesChecked1601 : (letI := codeOrder code1601; vertexVector code1601.Vertex) = vertices1601 :=
  vertexVector_of_increasing code1601 vertices1601 increasing1601

private theorem edgesChecked1601 : ((orderedEdges code1601) == edges1601) = true := Eq.refl true

private theorem adjRaw1601 : ((predecessorsFrom code1601 vertices1601 edges1601).toList == adj1601.toList) = true := Eq.refl true

private theorem adjChecked1601 : (letI := codeOrder code1601; indexedPredecessors code1601.graph) = adj1601 := by
  rw [← predecessorsFrom_eq, verticesChecked1601, beq_iff_eq.mp edgesChecked1601]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1601)

private theorem serial1601 : serialCode code1601 = [17, 289, 311, 561, 561] := Eq.refl [17, 289, 311, 561, 561]

private theorem decoded1601 : decodeKey 4 [17, 289, 311, 561, 561] = some code1601 := by
  rw [← serial1601]
  exact decodeKey_serial code1601 (by decide) (by decide +kernel)

private def code1602 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 0, 6].get⟩

private def adj1602 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 8, 14], [3, 4], [2, 8], [5, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1602 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (4, 1), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 2), (6, 2), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1602 : Vector Nat 15 := #v[0, 26, 54, 67, 32, 67, 40, 32, 40, 37, 23, 11, 11, 23, 37]

private theorem bfs1602 : bfsCheck 15 (adjData adj1602) (witnessData witness1602) = true := Eq.refl true

private theorem scores1602 : scoresCheck 15 2 (witnessData witness1602) scaled1602.toList = true := Eq.refl true

private theorem margin1602 : marginCheck 15 (adjData adj1602) scaled1602.toList = true := Eq.refl true

private def vertices1602 : Vector code1602.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1602.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1602.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1602.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1602.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1602.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1602.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1602.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1602.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1602.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1602.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1602.extra 4))⟩]

private def edges1602 : List (code1602.Vertex × code1602.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1602.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1602.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1602.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1602.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1602.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1602.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1602.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1602.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1602.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1602.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1602.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1602.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1602.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1602.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1602.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1602.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1602.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1602.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1602.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1602.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1602.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1602.extra 4))⟩, Sum.inl 3)]

private theorem increasing1602 : MostafaCompact.increasing (vertices1602.toList.map (vertexKey code1602)) = true := Eq.refl true

private theorem verticesChecked1602 : (letI := codeOrder code1602; vertexVector code1602.Vertex) = vertices1602 :=
  vertexVector_of_increasing code1602 vertices1602 increasing1602

private theorem edgesChecked1602 : ((orderedEdges code1602) == edges1602) = true := Eq.refl true

private theorem adjRaw1602 : ((predecessorsFrom code1602 vertices1602 edges1602).toList == adj1602.toList) = true := Eq.refl true

private theorem adjChecked1602 : (letI := codeOrder code1602; indexedPredecessors code1602.graph) = adj1602 := by
  rw [← predecessorsFrom_eq, verticesChecked1602, beq_iff_eq.mp edgesChecked1602]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1602)

private theorem serial1602 : serialCode code1602 = [17, 290, 306, 560, 566] := Eq.refl [17, 290, 306, 560, 566]

private theorem decoded1602 : decodeKey 4 [17, 290, 306, 560, 566] = some code1602 := by
  rw [← serial1602]
  exact decodeKey_serial code1602 (by decide) (by decide +kernel)

private def code1603 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 1, 5].get⟩

private def adj1603 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 10], [2, 6], [8, 9, 14], [3, 4], [2, 8], [5, 7], [3, 5], [3, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1603 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (6, 3), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 2), (6, 3), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1603 : Vector Nat 15 := #v[0, 78, 181, 179, 107, 179, 120, 107, 120, 76, 90, 53, 37, 53, 90]

private theorem bfs1603 : bfsCheck 15 (adjData adj1603) (witnessData witness1603) = true := Eq.refl true

private theorem scores1603 : scoresCheck 15 6 (witnessData witness1603) scaled1603.toList = true := Eq.refl true

private theorem margin1603 : marginCheck 15 (adjData adj1603) scaled1603.toList = true := Eq.refl true

private def vertices1603 : Vector code1603.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1603.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1603.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1603.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1603.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1603.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1603.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1603.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1603.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1603.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1603.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1603.extra 4))⟩]

private def edges1603 : List (code1603.Vertex × code1603.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1603.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1603.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1603.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1603.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1603.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1603.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1603.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1603.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1603.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1603.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1603.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1603.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1603.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1603.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1603.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1603.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1603.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1603.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1603.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1603.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1603.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1603.extra 4))⟩, Sum.inl 3)]

private theorem increasing1603 : MostafaCompact.increasing (vertices1603.toList.map (vertexKey code1603)) = true := Eq.refl true

private theorem verticesChecked1603 : (letI := codeOrder code1603; vertexVector code1603.Vertex) = vertices1603 :=
  vertexVector_of_increasing code1603 vertices1603 increasing1603

private theorem edgesChecked1603 : ((orderedEdges code1603) == edges1603) = true := Eq.refl true

private theorem adjRaw1603 : ((predecessorsFrom code1603 vertices1603 edges1603).toList == adj1603.toList) = true := Eq.refl true

private theorem adjChecked1603 : (letI := codeOrder code1603; indexedPredecessors code1603.graph) = adj1603 := by
  rw [← predecessorsFrom_eq, verticesChecked1603, beq_iff_eq.mp edgesChecked1603]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1603)

private theorem serial1603 : serialCode code1603 = [17, 290, 306, 561, 565] := Eq.refl [17, 290, 306, 561, 565]

private theorem decoded1603 : decodeKey 4 [17, 290, 306, 561, 565] = some code1603 := by
  rw [← serial1603]
  exact decodeKey_serial code1603 (by decide) (by decide +kernel)

private def code1604 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 2, 4].get⟩

private def adj1604 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 11], [2, 6], [8, 10, 14], [3, 4], [2, 8], [5, 7], [3, 10], [5, 9], [3, 12], [11, 13], [12, 14], [5, 13]]

private def witness1604 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (4, 2), (2, 1), (5, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (5, 1), (1, 1), (5, 2), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1604 : Vector Nat 15 := #v[0, 26, 64, 54, 38, 54, 40, 38, 40, 19, 19, 24, 15, 15, 24]

private theorem bfs1604 : bfsCheck 15 (adjData adj1604) (witnessData witness1604) = true := Eq.refl true

private theorem scores1604 : scoresCheck 15 2 (witnessData witness1604) scaled1604.toList = true := Eq.refl true

private theorem margin1604 : marginCheck 15 (adjData adj1604) scaled1604.toList = true := Eq.refl true

private def vertices1604 : Vector code1604.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1604.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1604.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1604.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1604.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1604.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1604.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1604.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1604.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1604.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1604.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1604.extra 4))⟩]

private def edges1604 : List (code1604.Vertex × code1604.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1604.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1604.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1604.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1604.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1604.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1604.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1604.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1604.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1604.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1604.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1604.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1604.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1604.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1604.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1604.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1604.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1604.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1604.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1604.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1604.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1604.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1604.extra 4))⟩, Sum.inl 3)]

private theorem increasing1604 : MostafaCompact.increasing (vertices1604.toList.map (vertexKey code1604)) = true := Eq.refl true

private theorem verticesChecked1604 : (letI := codeOrder code1604; vertexVector code1604.Vertex) = vertices1604 :=
  vertexVector_of_increasing code1604 vertices1604 increasing1604

private theorem edgesChecked1604 : ((orderedEdges code1604) == edges1604) = true := Eq.refl true

private theorem adjRaw1604 : ((predecessorsFrom code1604 vertices1604 edges1604).toList == adj1604.toList) = true := Eq.refl true

private theorem adjChecked1604 : (letI := codeOrder code1604; indexedPredecessors code1604.graph) = adj1604 := by
  rw [← predecessorsFrom_eq, verticesChecked1604, beq_iff_eq.mp edgesChecked1604]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1604)

private theorem serial1604 : serialCode code1604 = [17, 290, 306, 562, 564] := Eq.refl [17, 290, 306, 562, 564]

private theorem decoded1604 : decodeKey 4 [17, 290, 306, 562, 564] = some code1604 := by
  rw [← serial1604]
  exact decodeKey_serial code1604 (by decide) (by decide +kernel)

private def code1605 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 3, 3].get⟩

private def adj1605 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 12], [2, 6], [8, 11, 14], [3, 4], [2, 8], [5, 7], [3, 10], [9, 11], [5, 10], [3, 13], [12, 14], [5, 13]]

private def witness1605 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (4, 2), (1, 1), (4, 1), (5, 3), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (4, 1), (0, 1), (5, 3), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (5, 3), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 3), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1605 : Vector Nat 15 := #v[0, 78, 196, 157, 118, 157, 122, 118, 122, 61, 49, 61, 61, 49, 61]

private theorem bfs1605 : bfsCheck 15 (adjData adj1605) (witnessData witness1605) = true := Eq.refl true

private theorem scores1605 : scoresCheck 15 6 (witnessData witness1605) scaled1605.toList = true := Eq.refl true

private theorem margin1605 : marginCheck 15 (adjData adj1605) scaled1605.toList = true := Eq.refl true

private def vertices1605 : Vector code1605.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1605.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1605.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1605.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1605.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1605.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1605.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1605.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1605.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1605.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1605.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1605.extra 4))⟩]

private def edges1605 : List (code1605.Vertex × code1605.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1605.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1605.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1605.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1605.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1605.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1605.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1605.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1605.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1605.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1605.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1605.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1605.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1605.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1605.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1605.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1605.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1605.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1605.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1605.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1605.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1605.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1605.extra 4))⟩, Sum.inl 3)]

private theorem increasing1605 : MostafaCompact.increasing (vertices1605.toList.map (vertexKey code1605)) = true := Eq.refl true

private theorem verticesChecked1605 : (letI := codeOrder code1605; vertexVector code1605.Vertex) = vertices1605 :=
  vertexVector_of_increasing code1605 vertices1605 increasing1605

private theorem edgesChecked1605 : ((orderedEdges code1605) == edges1605) = true := Eq.refl true

private theorem adjRaw1605 : ((predecessorsFrom code1605 vertices1605 edges1605).toList == adj1605.toList) = true := Eq.refl true

private theorem adjChecked1605 : (letI := codeOrder code1605; indexedPredecessors code1605.graph) = adj1605 := by
  rw [← predecessorsFrom_eq, verticesChecked1605, beq_iff_eq.mp edgesChecked1605]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1605)

private theorem serial1605 : serialCode code1605 = [17, 290, 306, 563, 563] := Eq.refl [17, 290, 306, 563, 563]

private theorem decoded1605 : decodeKey 4 [17, 290, 306, 563, 563] = some code1605 := by
  rw [← serial1605]
  exact decodeKey_serial code1605 (by decide) (by decide +kernel)

private def code1606 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 0, 5].get⟩

private def adj1606 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 10], [2, 6], [3, 9, 14], [3, 4], [2, 8], [7, 9], [5, 8], [3, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1606 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1606 : Vector Nat 15 := #v[0, 26, 59, 73, 45, 63, 51, 25, 29, 35, 32, 16, 6, 12, 28]

private theorem bfs1606 : bfsCheck 15 (adjData adj1606) (witnessData witness1606) = true := Eq.refl true

private theorem scores1606 : scoresCheck 15 2 (witnessData witness1606) scaled1606.toList = true := Eq.refl true

private theorem margin1606 : marginCheck 15 (adjData adj1606) scaled1606.toList = true := Eq.refl true

private def vertices1606 : Vector code1606.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1606.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1606.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1606.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1606.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1606.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1606.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1606.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1606.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1606.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1606.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1606.extra 4))⟩]

private def edges1606 : List (code1606.Vertex × code1606.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1606.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1606.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1606.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1606.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1606.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1606.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1606.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1606.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1606.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1606.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1606.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1606.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1606.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1606.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1606.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1606.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1606.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1606.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1606.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1606.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1606.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1606.extra 4))⟩, Sum.inl 3)]

private theorem increasing1606 : MostafaCompact.increasing (vertices1606.toList.map (vertexKey code1606)) = true := Eq.refl true

private theorem verticesChecked1606 : (letI := codeOrder code1606; vertexVector code1606.Vertex) = vertices1606 :=
  vertexVector_of_increasing code1606 vertices1606 increasing1606

private theorem edgesChecked1606 : ((orderedEdges code1606) == edges1606) = true := Eq.refl true

private theorem adjRaw1606 : ((predecessorsFrom code1606 vertices1606 edges1606).toList == adj1606.toList) = true := Eq.refl true

private theorem adjChecked1606 : (letI := codeOrder code1606; indexedPredecessors code1606.graph) = adj1606 := by
  rw [← predecessorsFrom_eq, verticesChecked1606, beq_iff_eq.mp edgesChecked1606]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1606)

private theorem serial1606 : serialCode code1606 = [17, 290, 307, 560, 565] := Eq.refl [17, 290, 307, 560, 565]

private theorem decoded1606 : decodeKey 4 [17, 290, 307, 560, 565] = some code1606 := by
  rw [← serial1606]
  exact decodeKey_serial code1606 (by decide) (by decide +kernel)

private def code1607 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 1, 4].get⟩

private def adj1607 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 10, 11], [2, 6], [9, 10, 14], [3, 4], [2, 8], [7, 9], [5, 8], [3, 5], [3, 12], [11, 13], [12, 14], [5, 13]]

private def witness1607 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1607 : Vector Nat 15 := #v[0, 26, 63, 60, 42, 52, 46, 33, 34, 38, 24, 24, 13, 11, 20]

private theorem bfs1607 : bfsCheck 15 (adjData adj1607) (witnessData witness1607) = true := Eq.refl true

private theorem scores1607 : scoresCheck 15 2 (witnessData witness1607) scaled1607.toList = true := Eq.refl true

private theorem margin1607 : marginCheck 15 (adjData adj1607) scaled1607.toList = true := Eq.refl true

private def vertices1607 : Vector code1607.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1607.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1607.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1607.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1607.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1607.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1607.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1607.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1607.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1607.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1607.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1607.extra 4))⟩]

private def edges1607 : List (code1607.Vertex × code1607.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1607.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1607.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1607.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1607.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1607.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1607.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1607.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1607.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1607.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1607.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1607.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1607.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1607.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1607.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1607.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1607.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1607.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1607.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1607.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1607.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1607.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1607.extra 4))⟩, Sum.inl 3)]

private theorem increasing1607 : MostafaCompact.increasing (vertices1607.toList.map (vertexKey code1607)) = true := Eq.refl true

private theorem verticesChecked1607 : (letI := codeOrder code1607; vertexVector code1607.Vertex) = vertices1607 :=
  vertexVector_of_increasing code1607 vertices1607 increasing1607

private theorem edgesChecked1607 : ((orderedEdges code1607) == edges1607) = true := Eq.refl true

private theorem adjRaw1607 : ((predecessorsFrom code1607 vertices1607 edges1607).toList == adj1607.toList) = true := Eq.refl true

private theorem adjChecked1607 : (letI := codeOrder code1607; indexedPredecessors code1607.graph) = adj1607 := by
  rw [← predecessorsFrom_eq, verticesChecked1607, beq_iff_eq.mp edgesChecked1607]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1607)

private theorem serial1607 : serialCode code1607 = [17, 290, 307, 561, 564] := Eq.refl [17, 290, 307, 561, 564]

private theorem decoded1607 : decodeKey 4 [17, 290, 307, 561, 564] = some code1607 := by
  rw [← serial1607]
  exact decodeKey_serial code1607 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1596).take 12 = [[17, 289, 309, 561, 563], [17, 289, 309, 562, 562], [17, 289, 310, 560, 563], [17, 289, 310, 561, 562], [17, 289, 311, 560, 562], [17, 289, 311, 561, 561], [17, 290, 306, 560, 566], [17, 290, 306, 561, 565], [17, 290, 306, 562, 564], [17, 290, 306, 563, 563], [17, 290, 307, 560, 565], [17, 290, 307, 561, 564]] :=
  Eq.refl [[17, 289, 309, 561, 563], [17, 289, 309, 562, 562], [17, 289, 310, 560, 563], [17, 289, 310, 561, 562], [17, 289, 311, 560, 562], [17, 289, 311, 561, 561], [17, 290, 306, 560, 566], [17, 290, 306, 561, 565], [17, 290, 306, 562, 564], [17, 290, 306, 563, 563], [17, 290, 307, 560, 565], [17, 290, 307, 561, 564]]

theorem slice1596 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1596 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1596 (MostafaFinal.strict_of_compact code1596 adj1596 witness1596
    scaled1596 6 adjChecked1596.symm bfs1596 scores1596 margin1596)
  (scoresOn_cons decoded1597 (MostafaFinal.strict_of_compact code1597 adj1597 witness1597
    scaled1597 2 adjChecked1597.symm bfs1597 scores1597 margin1597)
  (scoresOn_cons decoded1598 (MostafaFinal.strict_of_compact code1598 adj1598 witness1598
    scaled1598 2 adjChecked1598.symm bfs1598 scores1598 margin1598)
  (scoresOn_cons decoded1599 (MostafaFinal.strict_of_compact code1599 adj1599 witness1599
    scaled1599 2 adjChecked1599.symm bfs1599 scores1599 margin1599)
  (scoresOn_cons decoded1600 (MostafaFinal.strict_of_compact code1600 adj1600 witness1600
    scaled1600 2 adjChecked1600.symm bfs1600 scores1600 margin1600)
  (scoresOn_cons decoded1601 (MostafaFinal.strict_of_compact code1601 adj1601 witness1601
    scaled1601 6 adjChecked1601.symm bfs1601 scores1601 margin1601)
  (scoresOn_cons decoded1602 (MostafaFinal.strict_of_compact code1602 adj1602 witness1602
    scaled1602 2 adjChecked1602.symm bfs1602 scores1602 margin1602)
  (scoresOn_cons decoded1603 (MostafaFinal.strict_of_compact code1603 adj1603 witness1603
    scaled1603 6 adjChecked1603.symm bfs1603 scores1603 margin1603)
  (scoresOn_cons decoded1604 (MostafaFinal.strict_of_compact code1604 adj1604 witness1604
    scaled1604 2 adjChecked1604.symm bfs1604 scores1604 margin1604)
  (scoresOn_cons decoded1605 (MostafaFinal.strict_of_compact code1605 adj1605 witness1605
    scaled1605 6 adjChecked1605.symm bfs1605 scores1605 margin1605)
  (scoresOn_cons decoded1606 (MostafaFinal.strict_of_compact code1606 adj1606 witness1606
    scaled1606 2 adjChecked1606.symm bfs1606 scores1606 margin1606)
  (scoresOn_cons decoded1607 (MostafaFinal.strict_of_compact code1607 adj1607 witness1607
    scaled1607 2 adjChecked1607.symm bfs1607 scores1607 margin1607)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1596N12
