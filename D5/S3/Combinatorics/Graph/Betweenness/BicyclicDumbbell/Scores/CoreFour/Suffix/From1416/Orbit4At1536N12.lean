/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1536N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1536 through 1547. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1536N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1536 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 4, 2, 2].get⟩

private def adj1536 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [6, 11, 13], [1, 5], [10, 12, 14], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [4, 9], [2, 12], [4, 11], [2, 14], [4, 13]]

private def witness1536 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (5, 1), (6, 3), (5, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (6, 3), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 2), (6, 3), (0, 1), (5, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 3), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 3), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (6, 3), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (5, 1), (6, 3), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 1), (1, 1), (6, 3), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1536 : Vector Nat 15 := #v[0, 152, 156, 120, 144, 128, 136, 104, 108, 116, 124, 59, 56, 59, 56]

private theorem bfs1536 : bfsCheck 15 (adjData adj1536) (witnessData witness1536) = true := Eq.refl true

private theorem scores1536 : scoresCheck 15 6 (witnessData witness1536) scaled1536.toList = true := Eq.refl true

private theorem margin1536 : marginCheck 15 (adjData adj1536) scaled1536.toList = true := Eq.refl true

private def vertices1536 : Vector code1536.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1536.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1536.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1536.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1536.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1536.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1536.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1536.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1536.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1536.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1536.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1536.extra 4))⟩]

private def edges1536 : List (code1536.Vertex × code1536.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1536.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1536.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1536.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1536.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1536.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1536.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1536.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1536.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1536.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1536.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1536.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1536.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1536.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1536.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1536.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1536.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1536.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1536.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1536.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1536.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1536.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1536.extra 4))⟩, Sum.inl 3)]

private theorem increasing1536 : MostafaCompact.increasing (vertices1536.toList.map (vertexKey code1536)) = true := Eq.refl true

private theorem verticesChecked1536 : (letI := codeOrder code1536; vertexVector code1536.Vertex) = vertices1536 :=
  vertexVector_of_increasing code1536 vertices1536 increasing1536

private theorem edgesChecked1536 : ((orderedEdges code1536) == edges1536) = true := Eq.refl true

private theorem adjRaw1536 : ((predecessorsFrom code1536 vertices1536 edges1536).toList == adj1536.toList) = true := Eq.refl true

private theorem adjChecked1536 : (letI := codeOrder code1536; indexedPredecessors code1536.graph) = adj1536 := by
  rw [← predecessorsFrom_eq, verticesChecked1536, beq_iff_eq.mp edgesChecked1536]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1536)

private theorem serial1536 : serialCode code1536 = [16, 291, 308, 562, 562] := Eq.refl [16, 291, 308, 562, 562]

private theorem decoded1536 : decodeKey 4 [16, 291, 308, 562, 562] = some code1536 := by
  rw [← serial1536]
  exact decodeKey_serial code1536 (by decide) (by decide +kernel)

private def code1537 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 5, 0, 3].get⟩

private def adj1537 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [4, 6, 12], [1, 5], [2, 11, 14], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 11], [4, 10], [2, 13], [12, 14], [4, 13]]

private def witness1537 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1537 : Vector Nat 15 := #v[0, 49, 65, 43, 59, 47, 51, 28, 29, 33, 37, 41, 13, 2, 11]

private theorem bfs1537 : bfsCheck 15 (adjData adj1537) (witnessData witness1537) = true := Eq.refl true

private theorem scores1537 : scoresCheck 15 2 (witnessData witness1537) scaled1537.toList = true := Eq.refl true

private theorem margin1537 : marginCheck 15 (adjData adj1537) scaled1537.toList = true := Eq.refl true

private def vertices1537 : Vector code1537.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1537.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1537.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1537.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1537.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1537.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1537.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1537.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1537.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1537.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1537.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1537.extra 4))⟩]

private def edges1537 : List (code1537.Vertex × code1537.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1537.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1537.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1537.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1537.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1537.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1537.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1537.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1537.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1537.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1537.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1537.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1537.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1537.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1537.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1537.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1537.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1537.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1537.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1537.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1537.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1537.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1537.extra 4))⟩, Sum.inl 3)]

private theorem increasing1537 : MostafaCompact.increasing (vertices1537.toList.map (vertexKey code1537)) = true := Eq.refl true

private theorem verticesChecked1537 : (letI := codeOrder code1537; vertexVector code1537.Vertex) = vertices1537 :=
  vertexVector_of_increasing code1537 vertices1537 increasing1537

private theorem edgesChecked1537 : ((orderedEdges code1537) == edges1537) = true := Eq.refl true

private theorem adjRaw1537 : ((predecessorsFrom code1537 vertices1537 edges1537).toList == adj1537.toList) = true := Eq.refl true

private theorem adjChecked1537 : (letI := codeOrder code1537; indexedPredecessors code1537.graph) = adj1537 := by
  rw [← predecessorsFrom_eq, verticesChecked1537, beq_iff_eq.mp edgesChecked1537]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1537)

private theorem serial1537 : serialCode code1537 = [16, 291, 309, 560, 563] := Eq.refl [16, 291, 309, 560, 563]

private theorem decoded1537 : decodeKey 4 [16, 291, 309, 560, 563] = some code1537 := by
  rw [← serial1537]
  exact decodeKey_serial code1537 (by decide) (by decide +kernel)

private def code1538 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 5, 1, 2].get⟩

private def adj1538 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [6, 11, 13], [1, 5], [11, 12, 14], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 12], [2, 4], [4, 10], [2, 14], [4, 13]]

private def witness1538 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (0, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (3, 1), (5, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (4, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (6, 2), (3, 1), (4, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (5, 1), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (6, 2), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1538 : Vector Nat 15 := #v[0, 53, 52, 44, 45, 46, 48, 34, 34, 36, 38, 26, 40, 12, 10]

private theorem bfs1538 : bfsCheck 15 (adjData adj1538) (witnessData witness1538) = true := Eq.refl true

private theorem scores1538 : scoresCheck 15 2 (witnessData witness1538) scaled1538.toList = true := Eq.refl true

private theorem margin1538 : marginCheck 15 (adjData adj1538) scaled1538.toList = true := Eq.refl true

private def vertices1538 : Vector code1538.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1538.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1538.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1538.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1538.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1538.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1538.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1538.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1538.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1538.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1538.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1538.extra 4))⟩]

private def edges1538 : List (code1538.Vertex × code1538.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1538.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1538.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1538.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1538.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1538.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1538.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1538.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1538.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1538.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1538.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1538.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1538.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1538.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1538.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1538.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1538.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1538.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1538.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1538.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1538.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1538.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1538.extra 4))⟩, Sum.inl 3)]

private theorem increasing1538 : MostafaCompact.increasing (vertices1538.toList.map (vertexKey code1538)) = true := Eq.refl true

private theorem verticesChecked1538 : (letI := codeOrder code1538; vertexVector code1538.Vertex) = vertices1538 :=
  vertexVector_of_increasing code1538 vertices1538 increasing1538

private theorem edgesChecked1538 : ((orderedEdges code1538) == edges1538) = true := Eq.refl true

private theorem adjRaw1538 : ((predecessorsFrom code1538 vertices1538 edges1538).toList == adj1538.toList) = true := Eq.refl true

private theorem adjChecked1538 : (letI := codeOrder code1538; indexedPredecessors code1538.graph) = adj1538 := by
  rw [← predecessorsFrom_eq, verticesChecked1538, beq_iff_eq.mp edgesChecked1538]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1538)

private theorem serial1538 : serialCode code1538 = [16, 291, 309, 561, 562] := Eq.refl [16, 291, 309, 561, 562]

private theorem decoded1538 : decodeKey 4 [16, 291, 309, 561, 562] = some code1538 := by
  rw [← serial1538]
  exact decodeKey_serial code1538 (by decide) (by decide +kernel)

private def code1539 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 6, 0, 2].get⟩

private def adj1539 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [4, 6, 12], [1, 5], [2, 13, 14], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 11], [10, 14], [2, 13], [4, 12], [4, 11]]

private def witness1539 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2), (7, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2), (6, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (6, 2), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 3), (5, 1)], #v[(3, 1), (2, 1), (6, 2), (3, 1), (5, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (7, 3), (6, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (3, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (6, 2), (2, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (6, 1), (7, 3), (6, 2), (5, 2), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (4, 2), (3, 2), (7, 3), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled1539 : Vector Nat 15 := #v[0, 165, 173, 138, 158, 144, 150, 104, 98, 102, 108, 114, 20, 17, 123]

private theorem bfs1539 : bfsCheck 15 (adjData adj1539) (witnessData witness1539) = true := Eq.refl true

private theorem scores1539 : scoresCheck 15 6 (witnessData witness1539) scaled1539.toList = true := Eq.refl true

private theorem margin1539 : marginCheck 15 (adjData adj1539) scaled1539.toList = true := Eq.refl true

private def vertices1539 : Vector code1539.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1539.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1539.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1539.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1539.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1539.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1539.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1539.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1539.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1539.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1539.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1539.extra 2))⟩]

private def edges1539 : List (code1539.Vertex × code1539.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1539.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1539.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1539.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1539.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1539.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1539.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1539.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1539.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1539.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1539.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1539.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1539.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1539.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1539.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1539.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1539.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1539.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1539.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1539.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1539.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1539.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1539.extra 4))⟩, Sum.inl 3)]

private theorem increasing1539 : MostafaCompact.increasing (vertices1539.toList.map (vertexKey code1539)) = true := Eq.refl true

private theorem verticesChecked1539 : (letI := codeOrder code1539; vertexVector code1539.Vertex) = vertices1539 :=
  vertexVector_of_increasing code1539 vertices1539 increasing1539

private theorem edgesChecked1539 : ((orderedEdges code1539) == edges1539) = true := Eq.refl true

private theorem adjRaw1539 : ((predecessorsFrom code1539 vertices1539 edges1539).toList == adj1539.toList) = true := Eq.refl true

private theorem adjChecked1539 : (letI := codeOrder code1539; indexedPredecessors code1539.graph) = adj1539 := by
  rw [← predecessorsFrom_eq, verticesChecked1539, beq_iff_eq.mp edgesChecked1539]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1539)

private theorem serial1539 : serialCode code1539 = [16, 291, 310, 560, 562] := Eq.refl [16, 291, 310, 560, 562]

private theorem decoded1539 : decodeKey 4 [16, 291, 310, 560, 562] = some code1539 := by
  rw [← serial1539]
  exact decodeKey_serial code1539 (by decide) (by decide +kernel)

private def code1540 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 6, 1, 1].get⟩

private def adj1540 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [6, 11, 13], [1, 5], [11, 13, 14], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 12], [2, 4], [10, 14], [2, 4], [4, 12]]

private def witness1540 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (5, 1), (6, 1), (6, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (4, 1), (6, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (0, 1), (4, 2), (3, 2), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (3, 1), (6, 2), (3, 1), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 2), (2, 1), (5, 2), (2, 1), (4, 2)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (4, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (6, 1), (3, 1), (5, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1)], #v[(4, 1), (3, 1), (6, 2), (4, 1), (4, 1), (5, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (5, 1), (3, 1), (6, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 2), (6, 1), (2, 1), (6, 2), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 2), (6, 2), (1, 1), (5, 2), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled1540 : Vector Nat 15 := #v[0, 58, 47, 46, 41, 46, 46, 40, 38, 38, 38, 16, 38, 16, 38]

private theorem bfs1540 : bfsCheck 15 (adjData adj1540) (witnessData witness1540) = true := Eq.refl true

private theorem scores1540 : scoresCheck 15 2 (witnessData witness1540) scaled1540.toList = true := Eq.refl true

private theorem margin1540 : marginCheck 15 (adjData adj1540) scaled1540.toList = true := Eq.refl true

private def vertices1540 : Vector code1540.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1540.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1540.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1540.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1540.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1540.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1540.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1540.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1540.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1540.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1540.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1540.extra 2))⟩]

private def edges1540 : List (code1540.Vertex × code1540.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1540.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1540.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1540.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1540.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1540.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1540.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1540.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1540.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1540.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1540.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1540.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1540.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1540.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1540.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1540.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1540.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1540.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1540.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1540.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1540.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1540.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1540.extra 4))⟩, Sum.inl 3)]

private theorem increasing1540 : MostafaCompact.increasing (vertices1540.toList.map (vertexKey code1540)) = true := Eq.refl true

private theorem verticesChecked1540 : (letI := codeOrder code1540; vertexVector code1540.Vertex) = vertices1540 :=
  vertexVector_of_increasing code1540 vertices1540 increasing1540

private theorem edgesChecked1540 : ((orderedEdges code1540) == edges1540) = true := Eq.refl true

private theorem adjRaw1540 : ((predecessorsFrom code1540 vertices1540 edges1540).toList == adj1540.toList) = true := Eq.refl true

private theorem adjChecked1540 : (letI := codeOrder code1540; indexedPredecessors code1540.graph) = adj1540 := by
  rw [← predecessorsFrom_eq, verticesChecked1540, beq_iff_eq.mp edgesChecked1540]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1540)

private theorem serial1540 : serialCode code1540 = [16, 291, 310, 561, 561] := Eq.refl [16, 291, 310, 561, 561]

private theorem decoded1540 : decodeKey 4 [16, 291, 310, 561, 561] = some code1540 := by
  rw [← serial1540]
  exact decodeKey_serial code1540 (by decide) (by decide +kernel)

private def code1541 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 4, 4, 0, 3].get⟩

private def adj1541 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [4, 10, 12], [1, 5], [2, 11, 14], [3, 6], [5, 10], [1, 8], [7, 9], [8, 11], [2, 6], [4, 9], [2, 13], [12, 14], [4, 13]]

private def witness1541 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (5, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (2, 1), (6, 1), (2, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (6, 1), (1, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1541 : Vector Nat 15 := #v[0, 46, 60, 34, 60, 38, 42, 34, 38, 42, 46, 46, 12, 2, 12]

private theorem bfs1541 : bfsCheck 15 (adjData adj1541) (witnessData witness1541) = true := Eq.refl true

private theorem scores1541 : scoresCheck 15 2 (witnessData witness1541) scaled1541.toList = true := Eq.refl true

private theorem margin1541 : marginCheck 15 (adjData adj1541) scaled1541.toList = true := Eq.refl true

private def vertices1541 : Vector code1541.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1541.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1541.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1541.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1541.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1541.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1541.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1541.extra 1))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1541.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1541.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1541.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1541.extra 4))⟩]

private def edges1541 : List (code1541.Vertex × code1541.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1541.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1541.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1541.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1541.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1541.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1541.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1541.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1541.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1541.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1541.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1541.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1541.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1541.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1541.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1541.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1541.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1541.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1541.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1541.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1541.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1541.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1541.extra 4))⟩, Sum.inl 3)]

private theorem increasing1541 : MostafaCompact.increasing (vertices1541.toList.map (vertexKey code1541)) = true := Eq.refl true

private theorem verticesChecked1541 : (letI := codeOrder code1541; vertexVector code1541.Vertex) = vertices1541 :=
  vertexVector_of_increasing code1541 vertices1541 increasing1541

private theorem edgesChecked1541 : ((orderedEdges code1541) == edges1541) = true := Eq.refl true

private theorem adjRaw1541 : ((predecessorsFrom code1541 vertices1541 edges1541).toList == adj1541.toList) = true := Eq.refl true

private theorem adjChecked1541 : (letI := codeOrder code1541; indexedPredecessors code1541.graph) = adj1541 := by
  rw [← predecessorsFrom_eq, verticesChecked1541, beq_iff_eq.mp edgesChecked1541]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1541)

private theorem serial1541 : serialCode code1541 = [16, 292, 308, 560, 563] := Eq.refl [16, 292, 308, 560, 563]

private theorem decoded1541 : decodeKey 4 [16, 292, 308, 560, 563] = some code1541 := by
  rw [← serial1541]
  exact decodeKey_serial code1541 (by decide) (by decide +kernel)

private def code1542 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 4, 4, 1, 2].get⟩

private def adj1542 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [10, 12, 13], [1, 5], [11, 12, 14], [3, 6], [5, 10], [1, 8], [7, 9], [8, 11], [2, 6], [4, 9], [2, 4], [2, 14], [4, 13]]

private def witness1542 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (7, 2), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (6, 2), (0, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (6, 2), (4, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (1, 1), (5, 1), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (6, 2), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (6, 2), (2, 1), (4, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (6, 1), (1, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1542 : Vector Nat 15 := #v[0, 51, 48, 38, 48, 40, 42, 38, 40, 42, 44, 44, 25, 10, 10]

private theorem bfs1542 : bfsCheck 15 (adjData adj1542) (witnessData witness1542) = true := Eq.refl true

private theorem scores1542 : scoresCheck 15 2 (witnessData witness1542) scaled1542.toList = true := Eq.refl true

private theorem margin1542 : marginCheck 15 (adjData adj1542) scaled1542.toList = true := Eq.refl true

private def vertices1542 : Vector code1542.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1542.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1542.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1542.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1542.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1542.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1542.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1542.extra 1))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1542.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1542.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1542.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1542.extra 4))⟩]

private def edges1542 : List (code1542.Vertex × code1542.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1542.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1542.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1542.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1542.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1542.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1542.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1542.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1542.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1542.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1542.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1542.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1542.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1542.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1542.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1542.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1542.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1542.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1542.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1542.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1542.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1542.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1542.extra 4))⟩, Sum.inl 3)]

private theorem increasing1542 : MostafaCompact.increasing (vertices1542.toList.map (vertexKey code1542)) = true := Eq.refl true

private theorem verticesChecked1542 : (letI := codeOrder code1542; vertexVector code1542.Vertex) = vertices1542 :=
  vertexVector_of_increasing code1542 vertices1542 increasing1542

private theorem edgesChecked1542 : ((orderedEdges code1542) == edges1542) = true := Eq.refl true

private theorem adjRaw1542 : ((predecessorsFrom code1542 vertices1542 edges1542).toList == adj1542.toList) = true := Eq.refl true

private theorem adjChecked1542 : (letI := codeOrder code1542; indexedPredecessors code1542.graph) = adj1542 := by
  rw [← predecessorsFrom_eq, verticesChecked1542, beq_iff_eq.mp edgesChecked1542]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1542)

private theorem serial1542 : serialCode code1542 = [16, 292, 308, 561, 562] := Eq.refl [16, 292, 308, 561, 562]

private theorem decoded1542 : decodeKey 4 [16, 292, 308, 561, 562] = some code1542 := by
  rw [← serial1542]
  exact decodeKey_serial code1542 (by decide) (by decide +kernel)

private def code1543 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 4, 5, 0, 2].get⟩

private def adj1543 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [4, 10, 13], [1, 5], [2, 12, 14], [3, 6], [5, 10], [1, 8], [7, 9], [8, 11], [2, 6], [9, 12], [4, 11], [2, 14], [4, 13]]

private def witness1543 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 3)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(7, 2), (6, 2), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (6, 2), (5, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (1, 1), (5, 1), (4, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (6, 2), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (4, 1), (7, 3), (6, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (6, 2), (2, 1), (3, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (6, 2), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (4, 1), (3, 1), (7, 3), (6, 2), (5, 2), (2, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 3), (7, 3), (2, 2), (6, 2), (1, 1), (5, 2), (4, 2), (6, 1), (5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1543 : Vector Nat 15 := #v[0, 155, 165, 124, 156, 130, 136, 106, 110, 116, 142, 122, 128, 19, 17]

private theorem bfs1543 : bfsCheck 15 (adjData adj1543) (witnessData witness1543) = true := Eq.refl true

private theorem scores1543 : scoresCheck 15 6 (witnessData witness1543) scaled1543.toList = true := Eq.refl true

private theorem margin1543 : marginCheck 15 (adjData adj1543) scaled1543.toList = true := Eq.refl true

private def vertices1543 : Vector code1543.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1543.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1543.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1543.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1543.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1543.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1543.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1543.extra 1))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1543.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1543.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1543.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1543.extra 4))⟩]

private def edges1543 : List (code1543.Vertex × code1543.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1543.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1543.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1543.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1543.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1543.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1543.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1543.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1543.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1543.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1543.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1543.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1543.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1543.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1543.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1543.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1543.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1543.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1543.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1543.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1543.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1543.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1543.extra 4))⟩, Sum.inl 3)]

private theorem increasing1543 : MostafaCompact.increasing (vertices1543.toList.map (vertexKey code1543)) = true := Eq.refl true

private theorem verticesChecked1543 : (letI := codeOrder code1543; vertexVector code1543.Vertex) = vertices1543 :=
  vertexVector_of_increasing code1543 vertices1543 increasing1543

private theorem edgesChecked1543 : ((orderedEdges code1543) == edges1543) = true := Eq.refl true

private theorem adjRaw1543 : ((predecessorsFrom code1543 vertices1543 edges1543).toList == adj1543.toList) = true := Eq.refl true

private theorem adjChecked1543 : (letI := codeOrder code1543; indexedPredecessors code1543.graph) = adj1543 := by
  rw [← predecessorsFrom_eq, verticesChecked1543, beq_iff_eq.mp edgesChecked1543]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1543)

private theorem serial1543 : serialCode code1543 = [16, 292, 309, 560, 562] := Eq.refl [16, 292, 309, 560, 562]

private theorem decoded1543 : decodeKey 4 [16, 292, 309, 560, 562] = some code1543 := by
  rw [← serial1543]
  exact decodeKey_serial code1543 (by decide) (by decide +kernel)

private def code1544 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 4, 5, 1, 1].get⟩

private def adj1544 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [10, 12, 14], [1, 5], [12, 13, 14], [3, 6], [5, 10], [1, 8], [7, 9], [8, 11], [2, 6], [9, 13], [2, 4], [4, 11], [2, 4]]

private def witness1544 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (7, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (6, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1), (6, 1), (6, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (2, 2), (6, 2), (0, 1), (5, 2), (4, 2), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (6, 1), (4, 1), (6, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (1, 1), (6, 2), (3, 1), (5, 2), (3, 1)], #v[(2, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (6, 1)], #v[(3, 1), (2, 1), (6, 2), (3, 1), (4, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (5, 1), (6, 1), (2, 1), (1, 1), (0, 1), (6, 2), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (5, 1), (6, 1), (6, 2), (0, 1), (5, 2), (2, 1), (4, 2), (2, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 1), (2, 1), (6, 1), (6, 2), (3, 1), (2, 1), (1, 1), (5, 2), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(6, 1), (5, 1), (3, 2), (6, 1), (1, 1), (6, 2), (5, 2), (4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1544 : Vector Nat 15 := #v[0, 56, 45, 44, 41, 44, 44, 40, 40, 40, 44, 40, 15, 40, 15]

private theorem bfs1544 : bfsCheck 15 (adjData adj1544) (witnessData witness1544) = true := Eq.refl true

private theorem scores1544 : scoresCheck 15 2 (witnessData witness1544) scaled1544.toList = true := Eq.refl true

private theorem margin1544 : marginCheck 15 (adjData adj1544) scaled1544.toList = true := Eq.refl true

private def vertices1544 : Vector code1544.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1544.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1544.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1544.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1544.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1544.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1544.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1544.extra 1))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1544.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1544.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1544.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1544.extra 4))⟩]

private def edges1544 : List (code1544.Vertex × code1544.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1544.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1544.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1544.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1544.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1544.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1544.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1544.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1544.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1544.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1544.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1544.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1544.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1544.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1544.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1544.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1544.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1544.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1544.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1544.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1544.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1544.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1544.extra 4))⟩, Sum.inl 3)]

private theorem increasing1544 : MostafaCompact.increasing (vertices1544.toList.map (vertexKey code1544)) = true := Eq.refl true

private theorem verticesChecked1544 : (letI := codeOrder code1544; vertexVector code1544.Vertex) = vertices1544 :=
  vertexVector_of_increasing code1544 vertices1544 increasing1544

private theorem edgesChecked1544 : ((orderedEdges code1544) == edges1544) = true := Eq.refl true

private theorem adjRaw1544 : ((predecessorsFrom code1544 vertices1544 edges1544).toList == adj1544.toList) = true := Eq.refl true

private theorem adjChecked1544 : (letI := codeOrder code1544; indexedPredecessors code1544.graph) = adj1544 := by
  rw [← predecessorsFrom_eq, verticesChecked1544, beq_iff_eq.mp edgesChecked1544]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1544)

private theorem serial1544 : serialCode code1544 = [16, 292, 309, 561, 561] := Eq.refl [16, 292, 309, 561, 561]

private theorem decoded1544 : decodeKey 4 [16, 292, 309, 561, 561] = some code1544 := by
  rw [← serial1544]
  exact decodeKey_serial code1544 (by decide) (by decide +kernel)

private def code1545 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 0, 10].get⟩

private def adj1545 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5], [2, 3, 14], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1545 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (6, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(8, 1), (7, 1), (6, 1), (6, 2), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1545 : Vector Nat 15 := #v[0, 26, 48, 55, 55, 49, 43, 37, 31, 25, 25, 31, 37, 43, 49]

private theorem bfs1545 : bfsCheck 15 (adjData adj1545) (witnessData witness1545) = true := Eq.refl true

private theorem scores1545 : scoresCheck 15 2 (witnessData witness1545) scaled1545.toList = true := Eq.refl true

private theorem margin1545 : marginCheck 15 (adjData adj1545) scaled1545.toList = true := Eq.refl true

private def vertices1545 : Vector code1545.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1545.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1545.extra 4))⟩]

private def edges1545 : List (code1545.Vertex × code1545.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1545.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1545.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1545.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1545.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1545.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1545.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1545.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1545.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1545.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1545.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1545.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1545.extra 4))⟩), (Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1545.extra 4))⟩, Sum.inl 3)]

private theorem increasing1545 : MostafaCompact.increasing (vertices1545.toList.map (vertexKey code1545)) = true := Eq.refl true

private theorem verticesChecked1545 : (letI := codeOrder code1545; vertexVector code1545.Vertex) = vertices1545 :=
  vertexVector_of_increasing code1545 vertices1545 increasing1545

private theorem edgesChecked1545 : ((orderedEdges code1545) == edges1545) = true := Eq.refl true

private theorem adjRaw1545 : ((predecessorsFrom code1545 vertices1545 edges1545).toList == adj1545.toList) = true := Eq.refl true

private theorem adjChecked1545 : (letI := codeOrder code1545; indexedPredecessors code1545.graph) = adj1545 := by
  rw [← predecessorsFrom_eq, verticesChecked1545, beq_iff_eq.mp edgesChecked1545]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1545)

private theorem serial1545 : serialCode code1545 = [17, 288, 304, 560, 570] := Eq.refl [17, 288, 304, 560, 570]

private theorem decoded1545 : decodeKey 4 [17, 288, 304, 560, 570] = some code1545 := by
  rw [← serial1545]
  exact decodeKey_serial code1545 (by decide) (by decide +kernel)

private def code1546 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 1, 9].get⟩

private def adj1546 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6], [2, 5, 14], [3, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1546 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (6, 3), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(8, 2), (7, 2), (6, 2), (5, 1), (5, 1), (6, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 3), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (3, 1), (4, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1546 : Vector Nat 15 := #v[0, 78, 184, 169, 169, 40, 140, 120, 100, 80, 70, 80, 100, 120, 140]

private theorem bfs1546 : bfsCheck 15 (adjData adj1546) (witnessData witness1546) = true := Eq.refl true

private theorem scores1546 : scoresCheck 15 6 (witnessData witness1546) scaled1546.toList = true := Eq.refl true

private theorem margin1546 : marginCheck 15 (adjData adj1546) scaled1546.toList = true := Eq.refl true

private def vertices1546 : Vector code1546.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1546.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1546.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1546.extra 4))⟩]

private def edges1546 : List (code1546.Vertex × code1546.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1546.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1546.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1546.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1546.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1546.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1546.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1546.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1546.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1546.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1546.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1546.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1546.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1546.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1546.extra 4))⟩, Sum.inl 3)]

private theorem increasing1546 : MostafaCompact.increasing (vertices1546.toList.map (vertexKey code1546)) = true := Eq.refl true

private theorem verticesChecked1546 : (letI := codeOrder code1546; vertexVector code1546.Vertex) = vertices1546 :=
  vertexVector_of_increasing code1546 vertices1546 increasing1546

private theorem edgesChecked1546 : ((orderedEdges code1546) == edges1546) = true := Eq.refl true

private theorem adjRaw1546 : ((predecessorsFrom code1546 vertices1546 edges1546).toList == adj1546.toList) = true := Eq.refl true

private theorem adjChecked1546 : (letI := codeOrder code1546; indexedPredecessors code1546.graph) = adj1546 := by
  rw [← predecessorsFrom_eq, verticesChecked1546, beq_iff_eq.mp edgesChecked1546]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1546)

private theorem serial1546 : serialCode code1546 = [17, 288, 304, 561, 569] := Eq.refl [17, 288, 304, 561, 569]

private theorem decoded1546 : decodeKey 4 [17, 288, 304, 561, 569] = some code1546 := by
  rw [← serial1546]
  exact decodeKey_serial code1546 (by decide) (by decide +kernel)

private def code1547 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 2, 8].get⟩

private def adj1547 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 6, 14], [3, 6], [4, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1547 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1547 : Vector Nat 15 := #v[0, 26, 68, 58, 58, 9, 9, 44, 36, 28, 21, 21, 28, 36, 44]

private theorem bfs1547 : bfsCheck 15 (adjData adj1547) (witnessData witness1547) = true := Eq.refl true

private theorem scores1547 : scoresCheck 15 2 (witnessData witness1547) scaled1547.toList = true := Eq.refl true

private theorem margin1547 : marginCheck 15 (adjData adj1547) scaled1547.toList = true := Eq.refl true

private def vertices1547 : Vector code1547.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1547.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1547.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1547.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1547.extra 4))⟩]

private def edges1547 : List (code1547.Vertex × code1547.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1547.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1547.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1547.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1547.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1547.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1547.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1547.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1547.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1547.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1547.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1547.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1547.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1547.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1547.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1547.extra 4))⟩, Sum.inl 3)]

private theorem increasing1547 : MostafaCompact.increasing (vertices1547.toList.map (vertexKey code1547)) = true := Eq.refl true

private theorem verticesChecked1547 : (letI := codeOrder code1547; vertexVector code1547.Vertex) = vertices1547 :=
  vertexVector_of_increasing code1547 vertices1547 increasing1547

private theorem edgesChecked1547 : ((orderedEdges code1547) == edges1547) = true := Eq.refl true

private theorem adjRaw1547 : ((predecessorsFrom code1547 vertices1547 edges1547).toList == adj1547.toList) = true := Eq.refl true

private theorem adjChecked1547 : (letI := codeOrder code1547; indexedPredecessors code1547.graph) = adj1547 := by
  rw [← predecessorsFrom_eq, verticesChecked1547, beq_iff_eq.mp edgesChecked1547]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1547)

private theorem serial1547 : serialCode code1547 = [17, 288, 304, 562, 568] := Eq.refl [17, 288, 304, 562, 568]

private theorem decoded1547 : decodeKey 4 [17, 288, 304, 562, 568] = some code1547 := by
  rw [← serial1547]
  exact decodeKey_serial code1547 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1536).take 12 = [[16, 291, 308, 562, 562], [16, 291, 309, 560, 563], [16, 291, 309, 561, 562], [16, 291, 310, 560, 562], [16, 291, 310, 561, 561], [16, 292, 308, 560, 563], [16, 292, 308, 561, 562], [16, 292, 309, 560, 562], [16, 292, 309, 561, 561], [17, 288, 304, 560, 570], [17, 288, 304, 561, 569], [17, 288, 304, 562, 568]] :=
  Eq.refl [[16, 291, 308, 562, 562], [16, 291, 309, 560, 563], [16, 291, 309, 561, 562], [16, 291, 310, 560, 562], [16, 291, 310, 561, 561], [16, 292, 308, 560, 563], [16, 292, 308, 561, 562], [16, 292, 309, 560, 562], [16, 292, 309, 561, 561], [17, 288, 304, 560, 570], [17, 288, 304, 561, 569], [17, 288, 304, 562, 568]]

theorem slice1536 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1536 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1536 (MostafaFinal.strict_of_compact code1536 adj1536 witness1536
    scaled1536 6 adjChecked1536.symm bfs1536 scores1536 margin1536)
  (scoresOn_cons decoded1537 (MostafaFinal.strict_of_compact code1537 adj1537 witness1537
    scaled1537 2 adjChecked1537.symm bfs1537 scores1537 margin1537)
  (scoresOn_cons decoded1538 (MostafaFinal.strict_of_compact code1538 adj1538 witness1538
    scaled1538 2 adjChecked1538.symm bfs1538 scores1538 margin1538)
  (scoresOn_cons decoded1539 (MostafaFinal.strict_of_compact code1539 adj1539 witness1539
    scaled1539 6 adjChecked1539.symm bfs1539 scores1539 margin1539)
  (scoresOn_cons decoded1540 (MostafaFinal.strict_of_compact code1540 adj1540 witness1540
    scaled1540 2 adjChecked1540.symm bfs1540 scores1540 margin1540)
  (scoresOn_cons decoded1541 (MostafaFinal.strict_of_compact code1541 adj1541 witness1541
    scaled1541 2 adjChecked1541.symm bfs1541 scores1541 margin1541)
  (scoresOn_cons decoded1542 (MostafaFinal.strict_of_compact code1542 adj1542 witness1542
    scaled1542 2 adjChecked1542.symm bfs1542 scores1542 margin1542)
  (scoresOn_cons decoded1543 (MostafaFinal.strict_of_compact code1543 adj1543 witness1543
    scaled1543 6 adjChecked1543.symm bfs1543 scores1543 margin1543)
  (scoresOn_cons decoded1544 (MostafaFinal.strict_of_compact code1544 adj1544 witness1544
    scaled1544 2 adjChecked1544.symm bfs1544 scores1544 margin1544)
  (scoresOn_cons decoded1545 (MostafaFinal.strict_of_compact code1545 adj1545 witness1545
    scaled1545 2 adjChecked1545.symm bfs1545 scores1545 margin1545)
  (scoresOn_cons decoded1546 (MostafaFinal.strict_of_compact code1546 adj1546 witness1546
    scaled1546 6 adjChecked1546.symm bfs1546 scores1546 margin1546)
  (scoresOn_cons decoded1547 (MostafaFinal.strict_of_compact code1547 adj1547 witness1547
    scaled1547 2 adjChecked1547.symm bfs1547 scores1547 margin1547)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1536N12
