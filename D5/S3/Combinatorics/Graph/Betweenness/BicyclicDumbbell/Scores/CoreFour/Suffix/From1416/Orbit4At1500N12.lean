/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1500N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1500 through 1511. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1500N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1500 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 1, 5].get⟩

private def adj1500 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 10], [1, 2], [8, 9, 14], [1, 6], [5, 7], [6, 8], [4, 7], [2, 4], [2, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1500 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 2), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1500 : Vector Nat 15 := #v[0, 48, 71, 48, 60, 22, 20, 24, 32, 36, 32, 20, 14, 17, 28]

private theorem bfs1500 : bfsCheck 15 (adjData adj1500) (witnessData witness1500) = true := Eq.refl true

private theorem scores1500 : scoresCheck 15 2 (witnessData witness1500) scaled1500.toList = true := Eq.refl true

private theorem margin1500 : marginCheck 15 (adjData adj1500) scaled1500.toList = true := Eq.refl true

private def vertices1500 : Vector code1500.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1500.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1500.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1500.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1500.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1500.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1500.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1500.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1500.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1500.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1500.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1500.extra 4))⟩]

private def edges1500 : List (code1500.Vertex × code1500.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1500.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1500.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1500.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1500.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1500.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1500.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1500.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1500.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1500.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1500.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1500.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1500.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1500.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1500.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1500.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1500.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1500.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1500.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1500.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1500.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1500.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1500.extra 4))⟩, Sum.inl 3)]

private theorem increasing1500 : MostafaCompact.increasing (vertices1500.toList.map (vertexKey code1500)) = true := Eq.refl true

private theorem verticesChecked1500 : (letI := codeOrder code1500; vertexVector code1500.Vertex) = vertices1500 :=
  vertexVector_of_increasing code1500 vertices1500 increasing1500

private theorem edgesChecked1500 : ((orderedEdges code1500) == edges1500) = true := Eq.refl true

private theorem adjRaw1500 : ((predecessorsFrom code1500 vertices1500 edges1500).toList == adj1500.toList) = true := Eq.refl true

private theorem adjChecked1500 : (letI := codeOrder code1500; indexedPredecessors code1500.graph) = adj1500 := by
  rw [← predecessorsFrom_eq, verticesChecked1500, beq_iff_eq.mp edgesChecked1500]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1500)

private theorem serial1500 : serialCode code1500 = [16, 289, 308, 561, 565] := Eq.refl [16, 289, 308, 561, 565]

private theorem decoded1500 : decodeKey 4 [16, 289, 308, 561, 565] = some code1500 := by
  rw [← serial1500]
  exact decodeKey_serial code1500 (by decide) (by decide +kernel)

private def code1501 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 2, 4].get⟩

private def adj1501 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [8, 10, 14], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [4, 9], [2, 12], [11, 13], [12, 14], [4, 13]]

private def witness1501 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 3), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (4, 2), (5, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1501 : Vector Nat 15 := #v[0, 152, 189, 139, 156, 84, 78, 85, 101, 84, 78, 82, 60, 54, 68]

private theorem bfs1501 : bfsCheck 15 (adjData adj1501) (witnessData witness1501) = true := Eq.refl true

private theorem scores1501 : scoresCheck 15 6 (witnessData witness1501) scaled1501.toList = true := Eq.refl true

private theorem margin1501 : marginCheck 15 (adjData adj1501) scaled1501.toList = true := Eq.refl true

private def vertices1501 : Vector code1501.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1501.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1501.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1501.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1501.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1501.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1501.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1501.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1501.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1501.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1501.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1501.extra 4))⟩]

private def edges1501 : List (code1501.Vertex × code1501.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1501.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1501.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1501.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1501.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1501.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1501.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1501.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1501.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1501.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1501.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1501.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1501.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1501.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1501.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1501.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1501.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1501.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1501.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1501.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1501.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1501.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1501.extra 4))⟩, Sum.inl 3)]

private theorem increasing1501 : MostafaCompact.increasing (vertices1501.toList.map (vertexKey code1501)) = true := Eq.refl true

private theorem verticesChecked1501 : (letI := codeOrder code1501; vertexVector code1501.Vertex) = vertices1501 :=
  vertexVector_of_increasing code1501 vertices1501 increasing1501

private theorem edgesChecked1501 : ((orderedEdges code1501) == edges1501) = true := Eq.refl true

private theorem adjRaw1501 : ((predecessorsFrom code1501 vertices1501 edges1501).toList == adj1501.toList) = true := Eq.refl true

private theorem adjChecked1501 : (letI := codeOrder code1501; indexedPredecessors code1501.graph) = adj1501 := by
  rw [← predecessorsFrom_eq, verticesChecked1501, beq_iff_eq.mp edgesChecked1501]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1501)

private theorem serial1501 : serialCode code1501 = [16, 289, 308, 562, 564] := Eq.refl [16, 289, 308, 562, 564]

private theorem decoded1501 : decodeKey 4 [16, 289, 308, 562, 564] = some code1501 := by
  rw [← serial1501]
  exact decodeKey_serial code1501 (by decide) (by decide +kernel)

private def code1502 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 3, 3].get⟩

private def adj1502 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 12], [1, 2], [8, 11, 14], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [9, 11], [4, 10], [2, 13], [12, 14], [4, 13]]

private def witness1502 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 2), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 2), (5, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (5, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1502 : Vector Nat 15 := #v[0, 52, 59, 46, 47, 30, 28, 30, 34, 25, 21, 21, 25, 21, 21]

private theorem bfs1502 : bfsCheck 15 (adjData adj1502) (witnessData witness1502) = true := Eq.refl true

private theorem scores1502 : scoresCheck 15 2 (witnessData witness1502) scaled1502.toList = true := Eq.refl true

private theorem margin1502 : marginCheck 15 (adjData adj1502) scaled1502.toList = true := Eq.refl true

private def vertices1502 : Vector code1502.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1502.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1502.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1502.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1502.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1502.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1502.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1502.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1502.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1502.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1502.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1502.extra 4))⟩]

private def edges1502 : List (code1502.Vertex × code1502.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1502.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1502.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1502.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1502.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1502.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1502.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1502.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1502.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1502.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1502.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1502.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1502.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1502.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1502.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1502.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1502.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1502.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1502.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1502.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1502.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1502.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1502.extra 4))⟩, Sum.inl 3)]

private theorem increasing1502 : MostafaCompact.increasing (vertices1502.toList.map (vertexKey code1502)) = true := Eq.refl true

private theorem verticesChecked1502 : (letI := codeOrder code1502; vertexVector code1502.Vertex) = vertices1502 :=
  vertexVector_of_increasing code1502 vertices1502 increasing1502

private theorem edgesChecked1502 : ((orderedEdges code1502) == edges1502) = true := Eq.refl true

private theorem adjRaw1502 : ((predecessorsFrom code1502 vertices1502 edges1502).toList == adj1502.toList) = true := Eq.refl true

private theorem adjChecked1502 : (letI := codeOrder code1502; indexedPredecessors code1502.graph) = adj1502 := by
  rw [← predecessorsFrom_eq, verticesChecked1502, beq_iff_eq.mp edgesChecked1502]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1502)

private theorem serial1502 : serialCode code1502 = [16, 289, 308, 563, 563] := Eq.refl [16, 289, 308, 563, 563]

private theorem decoded1502 : decodeKey 4 [16, 289, 308, 563, 563] = some code1502 := by
  rw [← serial1502]
  exact decodeKey_serial code1502 (by decide) (by decide +kernel)

private def code1503 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 0, 5].get⟩

private def adj1503 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 9, 14], [1, 6], [5, 7], [6, 8], [7, 9], [4, 8], [2, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1503 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1503 : Vector Nat 15 := #v[0, 53, 79, 53, 71, 23, 16, 19, 27, 37, 31, 15, 6, 13, 29]

private theorem bfs1503 : bfsCheck 15 (adjData adj1503) (witnessData witness1503) = true := Eq.refl true

private theorem scores1503 : scoresCheck 15 2 (witnessData witness1503) scaled1503.toList = true := Eq.refl true

private theorem margin1503 : marginCheck 15 (adjData adj1503) scaled1503.toList = true := Eq.refl true

private def vertices1503 : Vector code1503.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1503.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1503.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1503.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1503.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1503.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1503.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1503.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1503.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1503.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1503.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1503.extra 4))⟩]

private def edges1503 : List (code1503.Vertex × code1503.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1503.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1503.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1503.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1503.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1503.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1503.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1503.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1503.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1503.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1503.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1503.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1503.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1503.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1503.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1503.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1503.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1503.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1503.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1503.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1503.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1503.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1503.extra 4))⟩, Sum.inl 3)]

private theorem increasing1503 : MostafaCompact.increasing (vertices1503.toList.map (vertexKey code1503)) = true := Eq.refl true

private theorem verticesChecked1503 : (letI := codeOrder code1503; vertexVector code1503.Vertex) = vertices1503 :=
  vertexVector_of_increasing code1503 vertices1503 increasing1503

private theorem edgesChecked1503 : ((orderedEdges code1503) == edges1503) = true := Eq.refl true

private theorem adjRaw1503 : ((predecessorsFrom code1503 vertices1503 edges1503).toList == adj1503.toList) = true := Eq.refl true

private theorem adjChecked1503 : (letI := codeOrder code1503; indexedPredecessors code1503.graph) = adj1503 := by
  rw [← predecessorsFrom_eq, verticesChecked1503, beq_iff_eq.mp edgesChecked1503]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1503)

private theorem serial1503 : serialCode code1503 = [16, 289, 309, 560, 565] := Eq.refl [16, 289, 309, 560, 565]

private theorem decoded1503 : decodeKey 4 [16, 289, 309, 560, 565] = some code1503 := by
  rw [← serial1503]
  exact decodeKey_serial code1503 (by decide) (by decide +kernel)

private def code1504 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 1, 4].get⟩

private def adj1504 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [9, 10, 14], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [4, 8], [2, 12], [11, 13], [12, 14], [4, 13]]

private def witness1504 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1504 : Vector Nat 15 := #v[0, 54, 68, 51, 58, 28, 23, 24, 29, 35, 36, 24, 14, 12, 20]

private theorem bfs1504 : bfsCheck 15 (adjData adj1504) (witnessData witness1504) = true := Eq.refl true

private theorem scores1504 : scoresCheck 15 2 (witnessData witness1504) scaled1504.toList = true := Eq.refl true

private theorem margin1504 : marginCheck 15 (adjData adj1504) scaled1504.toList = true := Eq.refl true

private def vertices1504 : Vector code1504.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1504.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1504.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1504.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1504.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1504.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1504.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1504.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1504.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1504.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1504.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1504.extra 4))⟩]

private def edges1504 : List (code1504.Vertex × code1504.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1504.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1504.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1504.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1504.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1504.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1504.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1504.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1504.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1504.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1504.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1504.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1504.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1504.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1504.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1504.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1504.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1504.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1504.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1504.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1504.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1504.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1504.extra 4))⟩, Sum.inl 3)]

private theorem increasing1504 : MostafaCompact.increasing (vertices1504.toList.map (vertexKey code1504)) = true := Eq.refl true

private theorem verticesChecked1504 : (letI := codeOrder code1504; vertexVector code1504.Vertex) = vertices1504 :=
  vertexVector_of_increasing code1504 vertices1504 increasing1504

private theorem edgesChecked1504 : ((orderedEdges code1504) == edges1504) = true := Eq.refl true

private theorem adjRaw1504 : ((predecessorsFrom code1504 vertices1504 edges1504).toList == adj1504.toList) = true := Eq.refl true

private theorem adjChecked1504 : (letI := codeOrder code1504; indexedPredecessors code1504.graph) = adj1504 := by
  rw [← predecessorsFrom_eq, verticesChecked1504, beq_iff_eq.mp edgesChecked1504]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1504)

private theorem serial1504 : serialCode code1504 = [16, 289, 309, 561, 564] := Eq.refl [16, 289, 309, 561, 564]

private theorem decoded1504 : decodeKey 4 [16, 289, 309, 561, 564] = some code1504 := by
  rw [← serial1504]
  exact decodeKey_serial code1504 (by decide) (by decide +kernel)

private def code1505 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 2, 3].get⟩

private def adj1505 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 12], [1, 2], [10, 11, 14], [1, 6], [5, 7], [6, 8], [7, 11], [2, 10], [4, 9], [4, 8], [2, 13], [12, 14], [4, 13]]

private def witness1505 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1505 : Vector Nat 15 := #v[0, 55, 59, 49, 47, 32, 28, 28, 31, 26, 24, 35, 22, 18, 18]

private theorem bfs1505 : bfsCheck 15 (adjData adj1505) (witnessData witness1505) = true := Eq.refl true

private theorem scores1505 : scoresCheck 15 2 (witnessData witness1505) scaled1505.toList = true := Eq.refl true

private theorem margin1505 : marginCheck 15 (adjData adj1505) scaled1505.toList = true := Eq.refl true

private def vertices1505 : Vector code1505.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1505.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1505.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1505.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1505.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1505.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1505.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1505.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1505.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1505.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1505.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1505.extra 4))⟩]

private def edges1505 : List (code1505.Vertex × code1505.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1505.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1505.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1505.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1505.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1505.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1505.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1505.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1505.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1505.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1505.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1505.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1505.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1505.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1505.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1505.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1505.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1505.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1505.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1505.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1505.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1505.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1505.extra 4))⟩, Sum.inl 3)]

private theorem increasing1505 : MostafaCompact.increasing (vertices1505.toList.map (vertexKey code1505)) = true := Eq.refl true

private theorem verticesChecked1505 : (letI := codeOrder code1505; vertexVector code1505.Vertex) = vertices1505 :=
  vertexVector_of_increasing code1505 vertices1505 increasing1505

private theorem edgesChecked1505 : ((orderedEdges code1505) == edges1505) = true := Eq.refl true

private theorem adjRaw1505 : ((predecessorsFrom code1505 vertices1505 edges1505).toList == adj1505.toList) = true := Eq.refl true

private theorem adjChecked1505 : (letI := codeOrder code1505; indexedPredecessors code1505.graph) = adj1505 := by
  rw [← predecessorsFrom_eq, verticesChecked1505, beq_iff_eq.mp edgesChecked1505]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1505)

private theorem serial1505 : serialCode code1505 = [16, 289, 309, 562, 563] := Eq.refl [16, 289, 309, 562, 563]

private theorem decoded1505 : decodeKey 4 [16, 289, 309, 562, 563] = some code1505 := by
  rw [← serial1505]
  exact decodeKey_serial code1505 (by decide) (by decide +kernel)

private def code1506 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 6, 0, 4].get⟩

private def adj1506 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 13, 14], [1, 6], [5, 7], [6, 8], [7, 9], [8, 14], [2, 11], [10, 12], [11, 13], [4, 12], [4, 9]]

private def witness1506 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 3), (6, 2), (4, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 3), (6, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled1506 : Vector Nat 15 := #v[0, 174, 227, 165, 206, 93, 68, 62, 75, 96, 69, 26, 23, 63, 123]

private theorem bfs1506 : bfsCheck 15 (adjData adj1506) (witnessData witness1506) = true := Eq.refl true

private theorem scores1506 : scoresCheck 15 6 (witnessData witness1506) scaled1506.toList = true := Eq.refl true

private theorem margin1506 : marginCheck 15 (adjData adj1506) scaled1506.toList = true := Eq.refl true

private def vertices1506 : Vector code1506.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1506.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1506.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1506.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1506.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1506.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1506.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1506.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1506.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1506.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1506.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1506.extra 2))⟩]

private def edges1506 : List (code1506.Vertex × code1506.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1506.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1506.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1506.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1506.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1506.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1506.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1506.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1506.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1506.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1506.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1506.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1506.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1506.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1506.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1506.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1506.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1506.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1506.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1506.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1506.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1506.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1506.extra 4))⟩, Sum.inl 3)]

private theorem increasing1506 : MostafaCompact.increasing (vertices1506.toList.map (vertexKey code1506)) = true := Eq.refl true

private theorem verticesChecked1506 : (letI := codeOrder code1506; vertexVector code1506.Vertex) = vertices1506 :=
  vertexVector_of_increasing code1506 vertices1506 increasing1506

private theorem edgesChecked1506 : ((orderedEdges code1506) == edges1506) = true := Eq.refl true

private theorem adjRaw1506 : ((predecessorsFrom code1506 vertices1506 edges1506).toList == adj1506.toList) = true := Eq.refl true

private theorem adjChecked1506 : (letI := codeOrder code1506; indexedPredecessors code1506.graph) = adj1506 := by
  rw [← predecessorsFrom_eq, verticesChecked1506, beq_iff_eq.mp edgesChecked1506]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1506)

private theorem serial1506 : serialCode code1506 = [16, 289, 310, 560, 564] := Eq.refl [16, 289, 310, 560, 564]

private theorem decoded1506 : decodeKey 4 [16, 289, 310, 560, 564] = some code1506 := by
  rw [← serial1506]
  exact decodeKey_serial code1506 (by decide) (by decide +kernel)

private def code1507 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 6, 1, 3].get⟩

private def adj1507 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [9, 13, 14], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [8, 14], [2, 12], [11, 13], [4, 12], [4, 10]]

private def witness1507 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 1), (6, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (6, 2), (6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled1507 : Vector Nat 15 := #v[0, 58, 63, 52, 54, 34, 28, 26, 28, 33, 32, 18, 11, 15, 38]

private theorem bfs1507 : bfsCheck 15 (adjData adj1507) (witnessData witness1507) = true := Eq.refl true

private theorem scores1507 : scoresCheck 15 2 (witnessData witness1507) scaled1507.toList = true := Eq.refl true

private theorem margin1507 : marginCheck 15 (adjData adj1507) scaled1507.toList = true := Eq.refl true

private def vertices1507 : Vector code1507.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1507.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1507.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1507.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1507.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1507.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1507.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1507.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1507.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1507.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1507.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1507.extra 2))⟩]

private def edges1507 : List (code1507.Vertex × code1507.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1507.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1507.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1507.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1507.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1507.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1507.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1507.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1507.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1507.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1507.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1507.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1507.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1507.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1507.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1507.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1507.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1507.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1507.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1507.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1507.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1507.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1507.extra 4))⟩, Sum.inl 3)]

private theorem increasing1507 : MostafaCompact.increasing (vertices1507.toList.map (vertexKey code1507)) = true := Eq.refl true

private theorem verticesChecked1507 : (letI := codeOrder code1507; vertexVector code1507.Vertex) = vertices1507 :=
  vertexVector_of_increasing code1507 vertices1507 increasing1507

private theorem edgesChecked1507 : ((orderedEdges code1507) == edges1507) = true := Eq.refl true

private theorem adjRaw1507 : ((predecessorsFrom code1507 vertices1507 edges1507).toList == adj1507.toList) = true := Eq.refl true

private theorem adjChecked1507 : (letI := codeOrder code1507; indexedPredecessors code1507.graph) = adj1507 := by
  rw [← predecessorsFrom_eq, verticesChecked1507, beq_iff_eq.mp edgesChecked1507]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1507)

private theorem serial1507 : serialCode code1507 = [16, 289, 310, 561, 563] := Eq.refl [16, 289, 310, 561, 563]

private theorem decoded1507 : decodeKey 4 [16, 289, 310, 561, 563] = some code1507 := by
  rw [← serial1507]
  exact decodeKey_serial code1507 (by decide) (by decide +kernel)

private def code1508 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 6, 2, 2].get⟩

private def adj1508 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 12], [1, 2], [10, 13, 14], [1, 6], [5, 7], [6, 8], [7, 11], [2, 10], [4, 9], [8, 14], [2, 13], [4, 12], [4, 11]]

private def witness1508 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (7, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 3), (1, 1), (2, 1), (5, 2), (1, 1), (2, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 3), (2, 1), (3, 1), (5, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (6, 3), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (3, 1), (5, 1), (6, 2), (4, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 2), (5, 1), (2, 1), (6, 2), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (6, 3), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 2), (6, 3), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 3), (6, 3), (4, 2), (5, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1508 : Vector Nat 15 := #v[0, 176, 172, 152, 142, 110, 94, 88, 92, 67, 61, 100, 67, 61, 112]

private theorem bfs1508 : bfsCheck 15 (adjData adj1508) (witnessData witness1508) = true := Eq.refl true

private theorem scores1508 : scoresCheck 15 6 (witnessData witness1508) scaled1508.toList = true := Eq.refl true

private theorem margin1508 : marginCheck 15 (adjData adj1508) scaled1508.toList = true := Eq.refl true

private def vertices1508 : Vector code1508.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1508.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1508.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1508.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1508.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1508.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1508.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1508.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1508.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1508.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1508.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1508.extra 2))⟩]

private def edges1508 : List (code1508.Vertex × code1508.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1508.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1508.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1508.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1508.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1508.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1508.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1508.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1508.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1508.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1508.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1508.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1508.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1508.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1508.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1508.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1508.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1508.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1508.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1508.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1508.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1508.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1508.extra 4))⟩, Sum.inl 3)]

private theorem increasing1508 : MostafaCompact.increasing (vertices1508.toList.map (vertexKey code1508)) = true := Eq.refl true

private theorem verticesChecked1508 : (letI := codeOrder code1508; vertexVector code1508.Vertex) = vertices1508 :=
  vertexVector_of_increasing code1508 vertices1508 increasing1508

private theorem edgesChecked1508 : ((orderedEdges code1508) == edges1508) = true := Eq.refl true

private theorem adjRaw1508 : ((predecessorsFrom code1508 vertices1508 edges1508).toList == adj1508.toList) = true := Eq.refl true

private theorem adjChecked1508 : (letI := codeOrder code1508; indexedPredecessors code1508.graph) = adj1508 := by
  rw [← predecessorsFrom_eq, verticesChecked1508, beq_iff_eq.mp edgesChecked1508]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1508)

private theorem serial1508 : serialCode code1508 = [16, 289, 310, 562, 562] := Eq.refl [16, 289, 310, 562, 562]

private theorem decoded1508 : decodeKey 4 [16, 289, 310, 562, 562] = some code1508 := by
  rw [← serial1508]
  exact decodeKey_serial code1508 (by decide) (by decide +kernel)

private def code1509 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 7, 0, 3].get⟩

private def adj1509 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 12, 14], [1, 6], [5, 7], [6, 8], [7, 9], [8, 13], [2, 11], [10, 12], [4, 11], [9, 14], [4, 13]]

private def witness1509 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1509 : Vector Nat 15 := #v[0, 61, 69, 55, 63, 37, 29, 24, 25, 29, 13, 2, 11, 35, 43]

private theorem bfs1509 : bfsCheck 15 (adjData adj1509) (witnessData witness1509) = true := Eq.refl true

private theorem scores1509 : scoresCheck 15 2 (witnessData witness1509) scaled1509.toList = true := Eq.refl true

private theorem margin1509 : marginCheck 15 (adjData adj1509) scaled1509.toList = true := Eq.refl true

private def vertices1509 : Vector code1509.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1509.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1509.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1509.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1509.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1509.extra 2))⟩]

private def edges1509 : List (code1509.Vertex × code1509.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1509.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1509.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1509.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1509.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1509.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1509.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1509.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1509.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1509.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1509.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1509.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1509.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1509.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1509.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1509.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1509.extra 4))⟩, Sum.inl 3)]

private theorem increasing1509 : MostafaCompact.increasing (vertices1509.toList.map (vertexKey code1509)) = true := Eq.refl true

private theorem verticesChecked1509 : (letI := codeOrder code1509; vertexVector code1509.Vertex) = vertices1509 :=
  vertexVector_of_increasing code1509 vertices1509 increasing1509

private theorem edgesChecked1509 : ((orderedEdges code1509) == edges1509) = true := Eq.refl true

private theorem adjRaw1509 : ((predecessorsFrom code1509 vertices1509 edges1509).toList == adj1509.toList) = true := Eq.refl true

private theorem adjChecked1509 : (letI := codeOrder code1509; indexedPredecessors code1509.graph) = adj1509 := by
  rw [← predecessorsFrom_eq, verticesChecked1509, beq_iff_eq.mp edgesChecked1509]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1509)

private theorem serial1509 : serialCode code1509 = [16, 289, 311, 560, 563] := Eq.refl [16, 289, 311, 560, 563]

private theorem decoded1509 : decodeKey 4 [16, 289, 311, 560, 563] = some code1509 := by
  rw [← serial1509]
  exact decodeKey_serial code1509 (by decide) (by decide +kernel)

private def code1510 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 7, 1, 2].get⟩

private def adj1510 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [9, 12, 14], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [8, 13], [2, 12], [4, 11], [10, 14], [4, 13]]

private def witness1510 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (1, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (6, 2), (2, 1), (3, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 2), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (5, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (0, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 1), (6, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (4, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1510 : Vector Nat 15 := #v[0, 61, 56, 52, 48, 40, 34, 30, 30, 30, 32, 12, 10, 35, 40]

private theorem bfs1510 : bfsCheck 15 (adjData adj1510) (witnessData witness1510) = true := Eq.refl true

private theorem scores1510 : scoresCheck 15 2 (witnessData witness1510) scaled1510.toList = true := Eq.refl true

private theorem margin1510 : marginCheck 15 (adjData adj1510) scaled1510.toList = true := Eq.refl true

private def vertices1510 : Vector code1510.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1510.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1510.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1510.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1510.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1510.extra 2))⟩]

private def edges1510 : List (code1510.Vertex × code1510.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1510.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1510.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1510.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1510.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1510.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1510.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1510.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1510.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1510.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1510.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1510.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1510.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1510.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1510.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1510.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1510.extra 4))⟩, Sum.inl 3)]

private theorem increasing1510 : MostafaCompact.increasing (vertices1510.toList.map (vertexKey code1510)) = true := Eq.refl true

private theorem verticesChecked1510 : (letI := codeOrder code1510; vertexVector code1510.Vertex) = vertices1510 :=
  vertexVector_of_increasing code1510 vertices1510 increasing1510

private theorem edgesChecked1510 : ((orderedEdges code1510) == edges1510) = true := Eq.refl true

private theorem adjRaw1510 : ((predecessorsFrom code1510 vertices1510 edges1510).toList == adj1510.toList) = true := Eq.refl true

private theorem adjChecked1510 : (letI := codeOrder code1510; indexedPredecessors code1510.graph) = adj1510 := by
  rw [← predecessorsFrom_eq, verticesChecked1510, beq_iff_eq.mp edgesChecked1510]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1510)

private theorem serial1510 : serialCode code1510 = [16, 289, 311, 561, 562] := Eq.refl [16, 289, 311, 561, 562]

private theorem decoded1510 : decodeKey 4 [16, 289, 311, 561, 562] = some code1510 := by
  rw [← serial1510]
  exact decodeKey_serial code1510 (by decide) (by decide +kernel)

private def code1511 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 8, 0, 2].get⟩

private def adj1511 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 11, 14], [1, 6], [5, 7], [6, 8], [7, 9], [8, 12], [2, 11], [4, 10], [9, 13], [12, 14], [4, 13]]

private def witness1511 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 2), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 2), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (2, 1), (3, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 3), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (6, 2), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 3), (6, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (5, 1), (6, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 2), (5, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (0, 1), (1, 1), (5, 2), (4, 2), (3, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 2), (6, 2), (7, 3), (6, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1511 : Vector Nat 15 := #v[0, 189, 185, 162, 170, 126, 108, 92, 86, 90, 20, 17, 99, 114, 132]

private theorem bfs1511 : bfsCheck 15 (adjData adj1511) (witnessData witness1511) = true := Eq.refl true

private theorem scores1511 : scoresCheck 15 6 (witnessData witness1511) scaled1511.toList = true := Eq.refl true

private theorem margin1511 : marginCheck 15 (adjData adj1511) scaled1511.toList = true := Eq.refl true

private def vertices1511 : Vector code1511.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1511.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1511.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1511.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1511.extra 2))⟩]

private def edges1511 : List (code1511.Vertex × code1511.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1511.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1511.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1511.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1511.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1511.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1511.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1511.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1511.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1511.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1511.extra 2))⟩), (Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1511.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1511.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1511.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1511.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1511.extra 4))⟩, Sum.inl 3)]

private theorem increasing1511 : MostafaCompact.increasing (vertices1511.toList.map (vertexKey code1511)) = true := Eq.refl true

private theorem verticesChecked1511 : (letI := codeOrder code1511; vertexVector code1511.Vertex) = vertices1511 :=
  vertexVector_of_increasing code1511 vertices1511 increasing1511

private theorem edgesChecked1511 : ((orderedEdges code1511) == edges1511) = true := Eq.refl true

private theorem adjRaw1511 : ((predecessorsFrom code1511 vertices1511 edges1511).toList == adj1511.toList) = true := Eq.refl true

private theorem adjChecked1511 : (letI := codeOrder code1511; indexedPredecessors code1511.graph) = adj1511 := by
  rw [← predecessorsFrom_eq, verticesChecked1511, beq_iff_eq.mp edgesChecked1511]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1511)

private theorem serial1511 : serialCode code1511 = [16, 289, 312, 560, 562] := Eq.refl [16, 289, 312, 560, 562]

private theorem decoded1511 : decodeKey 4 [16, 289, 312, 560, 562] = some code1511 := by
  rw [← serial1511]
  exact decodeKey_serial code1511 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1500).take 12 = [[16, 289, 308, 561, 565], [16, 289, 308, 562, 564], [16, 289, 308, 563, 563], [16, 289, 309, 560, 565], [16, 289, 309, 561, 564], [16, 289, 309, 562, 563], [16, 289, 310, 560, 564], [16, 289, 310, 561, 563], [16, 289, 310, 562, 562], [16, 289, 311, 560, 563], [16, 289, 311, 561, 562], [16, 289, 312, 560, 562]] :=
  Eq.refl [[16, 289, 308, 561, 565], [16, 289, 308, 562, 564], [16, 289, 308, 563, 563], [16, 289, 309, 560, 565], [16, 289, 309, 561, 564], [16, 289, 309, 562, 563], [16, 289, 310, 560, 564], [16, 289, 310, 561, 563], [16, 289, 310, 562, 562], [16, 289, 311, 560, 563], [16, 289, 311, 561, 562], [16, 289, 312, 560, 562]]

theorem slice1500 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1500 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1500 (MostafaFinal.strict_of_compact code1500 adj1500 witness1500
    scaled1500 2 adjChecked1500.symm bfs1500 scores1500 margin1500)
  (scoresOn_cons decoded1501 (MostafaFinal.strict_of_compact code1501 adj1501 witness1501
    scaled1501 6 adjChecked1501.symm bfs1501 scores1501 margin1501)
  (scoresOn_cons decoded1502 (MostafaFinal.strict_of_compact code1502 adj1502 witness1502
    scaled1502 2 adjChecked1502.symm bfs1502 scores1502 margin1502)
  (scoresOn_cons decoded1503 (MostafaFinal.strict_of_compact code1503 adj1503 witness1503
    scaled1503 2 adjChecked1503.symm bfs1503 scores1503 margin1503)
  (scoresOn_cons decoded1504 (MostafaFinal.strict_of_compact code1504 adj1504 witness1504
    scaled1504 2 adjChecked1504.symm bfs1504 scores1504 margin1504)
  (scoresOn_cons decoded1505 (MostafaFinal.strict_of_compact code1505 adj1505 witness1505
    scaled1505 2 adjChecked1505.symm bfs1505 scores1505 margin1505)
  (scoresOn_cons decoded1506 (MostafaFinal.strict_of_compact code1506 adj1506 witness1506
    scaled1506 6 adjChecked1506.symm bfs1506 scores1506 margin1506)
  (scoresOn_cons decoded1507 (MostafaFinal.strict_of_compact code1507 adj1507 witness1507
    scaled1507 2 adjChecked1507.symm bfs1507 scores1507 margin1507)
  (scoresOn_cons decoded1508 (MostafaFinal.strict_of_compact code1508 adj1508 witness1508
    scaled1508 6 adjChecked1508.symm bfs1508 scores1508 margin1508)
  (scoresOn_cons decoded1509 (MostafaFinal.strict_of_compact code1509 adj1509 witness1509
    scaled1509 2 adjChecked1509.symm bfs1509 scores1509 margin1509)
  (scoresOn_cons decoded1510 (MostafaFinal.strict_of_compact code1510 adj1510 witness1510
    scaled1510 2 adjChecked1510.symm bfs1510 scores1510 margin1510)
  (scoresOn_cons decoded1511 (MostafaFinal.strict_of_compact code1511 adj1511 witness1511
    scaled1511 6 adjChecked1511.symm bfs1511 scores1511 margin1511)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1500N12
