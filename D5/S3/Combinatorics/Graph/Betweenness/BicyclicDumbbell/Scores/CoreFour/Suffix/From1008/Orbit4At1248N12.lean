/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1248N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1248 through 1259. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1248N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1248 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 2, 2].get⟩

private def adj1248 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [6, 10, 12], [1, 5], [9, 11, 13], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 11], [4, 10], [2, 13], [4, 12]]

private def witness1248 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (5, 1), (5, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 2), (5, 1), (0, 1), (5, 2), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (1, 1), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1248 : Vector Nat 14 := #v[0, 44, 42, 32, 42, 34, 36, 32, 34, 36, 15, 15, 15, 15]

private theorem bfs1248 : bfsCheck 14 (adjData adj1248) (witnessData witness1248) = true := Eq.refl true

private theorem scores1248 : scoresCheck 14 2 (witnessData witness1248) scaled1248.toList = true := Eq.refl true

private theorem margin1248 : marginCheck 14 (adjData adj1248) scaled1248.toList = true := Eq.refl true

private def vertices1248 : Vector code1248.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1248.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1248.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1248.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1248.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1248.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1248.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1248.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1248.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1248.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1248.extra 4))⟩]

private def edges1248 : List (code1248.Vertex × code1248.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1248.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1248.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1248.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1248.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1248.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1248.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1248.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1248.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1248.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1248.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1248.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1248.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1248.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1248.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1248.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1248.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1248.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1248.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1248.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1248.extra 4))⟩, Sum.inl 3)]

private theorem increasing1248 : MostafaCompact.increasing (vertices1248.toList.map (vertexKey code1248)) = true := Eq.refl true

private theorem verticesChecked1248 : (letI := codeOrder code1248; vertexVector code1248.Vertex) = vertices1248 :=
  vertexVector_of_increasing code1248 vertices1248 increasing1248

private theorem edgesChecked1248 : ((orderedEdges code1248) == edges1248) = true := Eq.refl true

private theorem adjRaw1248 : ((predecessorsFrom code1248 vertices1248 edges1248).toList == adj1248.toList) = true := Eq.refl true

private theorem adjChecked1248 : (letI := codeOrder code1248; indexedPredecessors code1248.graph) = adj1248 := by
  rw [← predecessorsFrom_eq, verticesChecked1248, beq_iff_eq.mp edgesChecked1248]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1248)

private theorem serial1248 : serialCode code1248 = [16, 291, 307, 562, 562] := Eq.refl [16, 291, 307, 562, 562]

private theorem decoded1248 : decodeKey 4 [16, 291, 307, 562, 562] = some code1248 := by
  rw [← serial1248]
  exact decodeKey_serial code1248 (by decide) (by decide +kernel)

private def code1249 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 4, 0, 3].get⟩

private def adj1249 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [4, 6, 11], [1, 5], [2, 10, 13], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [4, 9], [2, 12], [11, 13], [4, 12]]

private def witness1249 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (5, 2), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1249 : Vector Nat 14 := #v[0, 41, 55, 34, 51, 38, 42, 25, 28, 32, 36, 12, 2, 10]

private theorem bfs1249 : bfsCheck 14 (adjData adj1249) (witnessData witness1249) = true := Eq.refl true

private theorem scores1249 : scoresCheck 14 2 (witnessData witness1249) scaled1249.toList = true := Eq.refl true

private theorem margin1249 : marginCheck 14 (adjData adj1249) scaled1249.toList = true := Eq.refl true

private def vertices1249 : Vector code1249.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1249.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1249.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1249.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1249.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1249.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1249.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1249.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1249.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1249.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1249.extra 4))⟩]

private def edges1249 : List (code1249.Vertex × code1249.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1249.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1249.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1249.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1249.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1249.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1249.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1249.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1249.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1249.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1249.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1249.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1249.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1249.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1249.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1249.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1249.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1249.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1249.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1249.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1249.extra 4))⟩, Sum.inl 3)]

private theorem increasing1249 : MostafaCompact.increasing (vertices1249.toList.map (vertexKey code1249)) = true := Eq.refl true

private theorem verticesChecked1249 : (letI := codeOrder code1249; vertexVector code1249.Vertex) = vertices1249 :=
  vertexVector_of_increasing code1249 vertices1249 increasing1249

private theorem edgesChecked1249 : ((orderedEdges code1249) == edges1249) = true := Eq.refl true

private theorem adjRaw1249 : ((predecessorsFrom code1249 vertices1249 edges1249).toList == adj1249.toList) = true := Eq.refl true

private theorem adjChecked1249 : (letI := codeOrder code1249; indexedPredecessors code1249.graph) = adj1249 := by
  rw [← predecessorsFrom_eq, verticesChecked1249, beq_iff_eq.mp edgesChecked1249]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1249)

private theorem serial1249 : serialCode code1249 = [16, 291, 308, 560, 563] := Eq.refl [16, 291, 308, 560, 563]

private theorem decoded1249 : decodeKey 4 [16, 291, 308, 560, 563] = some code1249 := by
  rw [← serial1249]
  exact decodeKey_serial code1249 (by decide) (by decide +kernel)

private def code1250 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 4, 1, 2].get⟩

private def adj1250 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [6, 11, 12], [1, 5], [10, 11, 13], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [4, 9], [2, 4], [2, 13], [4, 12]]

private def witness1250 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (5, 1), (0, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1250 : Vector Nat 14 := #v[0, 45, 43, 35, 39, 37, 39, 30, 31, 33, 35, 20, 10, 9]

private theorem bfs1250 : bfsCheck 14 (adjData adj1250) (witnessData witness1250) = true := Eq.refl true

private theorem scores1250 : scoresCheck 14 2 (witnessData witness1250) scaled1250.toList = true := Eq.refl true

private theorem margin1250 : marginCheck 14 (adjData adj1250) scaled1250.toList = true := Eq.refl true

private def vertices1250 : Vector code1250.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1250.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1250.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1250.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1250.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1250.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1250.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1250.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1250.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1250.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1250.extra 4))⟩]

private def edges1250 : List (code1250.Vertex × code1250.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1250.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1250.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1250.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1250.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1250.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1250.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1250.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1250.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1250.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1250.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1250.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1250.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1250.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1250.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1250.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1250.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1250.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1250.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1250.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1250.extra 4))⟩, Sum.inl 3)]

private theorem increasing1250 : MostafaCompact.increasing (vertices1250.toList.map (vertexKey code1250)) = true := Eq.refl true

private theorem verticesChecked1250 : (letI := codeOrder code1250; vertexVector code1250.Vertex) = vertices1250 :=
  vertexVector_of_increasing code1250 vertices1250 increasing1250

private theorem edgesChecked1250 : ((orderedEdges code1250) == edges1250) = true := Eq.refl true

private theorem adjRaw1250 : ((predecessorsFrom code1250 vertices1250 edges1250).toList == adj1250.toList) = true := Eq.refl true

private theorem adjChecked1250 : (letI := codeOrder code1250; indexedPredecessors code1250.graph) = adj1250 := by
  rw [← predecessorsFrom_eq, verticesChecked1250, beq_iff_eq.mp edgesChecked1250]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1250)

private theorem serial1250 : serialCode code1250 = [16, 291, 308, 561, 562] := Eq.refl [16, 291, 308, 561, 562]

private theorem decoded1250 : decodeKey 4 [16, 291, 308, 561, 562] = some code1250 := by
  rw [← serial1250]
  exact decodeKey_serial code1250 (by decide) (by decide +kernel)

private def code1251 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 5, 0, 2].get⟩

private def adj1251 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [4, 6, 12], [1, 5], [2, 11, 13], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 11], [4, 10], [2, 13], [4, 12]]

private def witness1251 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (6, 1), (6, 2), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (4, 2), (3, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1251 : Vector Nat 14 := #v[0, 46, 49, 38, 44, 40, 42, 28, 28, 30, 32, 34, 6, 5]

private theorem bfs1251 : bfsCheck 14 (adjData adj1251) (witnessData witness1251) = true := Eq.refl true

private theorem scores1251 : scoresCheck 14 2 (witnessData witness1251) scaled1251.toList = true := Eq.refl true

private theorem margin1251 : marginCheck 14 (adjData adj1251) scaled1251.toList = true := Eq.refl true

private def vertices1251 : Vector code1251.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1251.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1251.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1251.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1251.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1251.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1251.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1251.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1251.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1251.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1251.extra 4))⟩]

private def edges1251 : List (code1251.Vertex × code1251.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1251.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1251.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1251.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1251.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1251.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1251.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1251.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1251.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1251.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1251.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1251.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1251.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1251.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1251.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1251.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1251.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1251.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1251.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1251.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1251.extra 4))⟩, Sum.inl 3)]

private theorem increasing1251 : MostafaCompact.increasing (vertices1251.toList.map (vertexKey code1251)) = true := Eq.refl true

private theorem verticesChecked1251 : (letI := codeOrder code1251; vertexVector code1251.Vertex) = vertices1251 :=
  vertexVector_of_increasing code1251 vertices1251 increasing1251

private theorem edgesChecked1251 : ((orderedEdges code1251) == edges1251) = true := Eq.refl true

private theorem adjRaw1251 : ((predecessorsFrom code1251 vertices1251 edges1251).toList == adj1251.toList) = true := Eq.refl true

private theorem adjChecked1251 : (letI := codeOrder code1251; indexedPredecessors code1251.graph) = adj1251 := by
  rw [← predecessorsFrom_eq, verticesChecked1251, beq_iff_eq.mp edgesChecked1251]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1251)

private theorem serial1251 : serialCode code1251 = [16, 291, 309, 560, 562] := Eq.refl [16, 291, 309, 560, 562]

private theorem decoded1251 : decodeKey 4 [16, 291, 309, 560, 562] = some code1251 := by
  rw [← serial1251]
  exact decodeKey_serial code1251 (by decide) (by decide +kernel)

private def code1252 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 5, 1, 1].get⟩

private def adj1252 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [6, 11, 13], [1, 5], [11, 12, 13], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [9, 12], [2, 4], [4, 10], [2, 4]]

private def witness1252 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 3), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 3), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (5, 1), (6, 3), (5, 2), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 3), (4, 1)], #v[(7, 3), (6, 3), (2, 2), (5, 2), (0, 1), (4, 2), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 3), (3, 1), (5, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 3), (5, 2), (2, 1), (4, 2), (2, 1)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (4, 1), (6, 2)], #v[(3, 1), (2, 1), (6, 3), (3, 1), (4, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (5, 1), (6, 3), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 1), (2, 1), (6, 3), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(6, 1), (5, 1), (3, 2), (6, 3), (1, 1), (5, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1252 : Vector Nat 14 := #v[0, 146, 125, 116, 109, 118, 120, 96, 94, 96, 98, 42, 100, 42]

private theorem bfs1252 : bfsCheck 14 (adjData adj1252) (witnessData witness1252) = true := Eq.refl true

private theorem scores1252 : scoresCheck 14 6 (witnessData witness1252) scaled1252.toList = true := Eq.refl true

private theorem margin1252 : marginCheck 14 (adjData adj1252) scaled1252.toList = true := Eq.refl true

private def vertices1252 : Vector code1252.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1252.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1252.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1252.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1252.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1252.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1252.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1252.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1252.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1252.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1252.extra 4))⟩]

private def edges1252 : List (code1252.Vertex × code1252.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1252.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1252.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1252.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1252.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1252.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1252.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1252.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1252.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1252.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1252.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1252.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1252.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1252.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1252.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1252.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1252.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1252.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1252.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1252.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1252.extra 4))⟩, Sum.inl 3)]

private theorem increasing1252 : MostafaCompact.increasing (vertices1252.toList.map (vertexKey code1252)) = true := Eq.refl true

private theorem verticesChecked1252 : (letI := codeOrder code1252; vertexVector code1252.Vertex) = vertices1252 :=
  vertexVector_of_increasing code1252 vertices1252 increasing1252

private theorem edgesChecked1252 : ((orderedEdges code1252) == edges1252) = true := Eq.refl true

private theorem adjRaw1252 : ((predecessorsFrom code1252 vertices1252 edges1252).toList == adj1252.toList) = true := Eq.refl true

private theorem adjChecked1252 : (letI := codeOrder code1252; indexedPredecessors code1252.graph) = adj1252 := by
  rw [← predecessorsFrom_eq, verticesChecked1252, beq_iff_eq.mp edgesChecked1252]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1252)

private theorem serial1252 : serialCode code1252 = [16, 291, 309, 561, 561] := Eq.refl [16, 291, 309, 561, 561]

private theorem decoded1252 : decodeKey 4 [16, 291, 309, 561, 561] = some code1252 := by
  rw [← serial1252]
  exact decodeKey_serial code1252 (by decide) (by decide +kernel)

private def code1253 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 4, 4, 0, 2].get⟩

private def adj1253 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [4, 10, 12], [1, 5], [2, 11, 13], [3, 6], [5, 10], [1, 8], [7, 9], [8, 11], [2, 6], [4, 9], [2, 13], [4, 12]]

private def witness1253 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (5, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (5, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (4, 1), (3, 1), (6, 2), (5, 2), (4, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 2), (6, 2), (1, 1), (5, 2), (4, 2), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1253 : Vector Nat 14 := #v[0, 44, 45, 32, 45, 34, 36, 32, 34, 36, 38, 38, 5, 5]

private theorem bfs1253 : bfsCheck 14 (adjData adj1253) (witnessData witness1253) = true := Eq.refl true

private theorem scores1253 : scoresCheck 14 2 (witnessData witness1253) scaled1253.toList = true := Eq.refl true

private theorem margin1253 : marginCheck 14 (adjData adj1253) scaled1253.toList = true := Eq.refl true

private def vertices1253 : Vector code1253.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1253.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1253.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1253.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1253.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1253.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1253.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1253.extra 1))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1253.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1253.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1253.extra 4))⟩]

private def edges1253 : List (code1253.Vertex × code1253.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1253.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1253.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1253.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1253.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1253.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1253.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1253.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1253.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1253.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1253.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1253.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1253.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1253.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1253.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1253.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1253.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1253.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1253.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1253.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1253.extra 4))⟩, Sum.inl 3)]

private theorem increasing1253 : MostafaCompact.increasing (vertices1253.toList.map (vertexKey code1253)) = true := Eq.refl true

private theorem verticesChecked1253 : (letI := codeOrder code1253; vertexVector code1253.Vertex) = vertices1253 :=
  vertexVector_of_increasing code1253 vertices1253 increasing1253

private theorem edgesChecked1253 : ((orderedEdges code1253) == edges1253) = true := Eq.refl true

private theorem adjRaw1253 : ((predecessorsFrom code1253 vertices1253 edges1253).toList == adj1253.toList) = true := Eq.refl true

private theorem adjChecked1253 : (letI := codeOrder code1253; indexedPredecessors code1253.graph) = adj1253 := by
  rw [← predecessorsFrom_eq, verticesChecked1253, beq_iff_eq.mp edgesChecked1253]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1253)

private theorem serial1253 : serialCode code1253 = [16, 292, 308, 560, 562] := Eq.refl [16, 292, 308, 560, 562]

private theorem decoded1253 : decodeKey 4 [16, 292, 308, 560, 562] = some code1253 := by
  rw [← serial1253]
  exact decodeKey_serial code1253 (by decide) (by decide +kernel)

private def code1254 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 4, 4, 1, 1].get⟩

private def adj1254 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [10, 12, 13], [1, 5], [11, 12, 13], [3, 6], [5, 10], [1, 8], [7, 9], [8, 11], [2, 6], [4, 9], [2, 4], [2, 4]]

private def witness1254 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (7, 2), (7, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (6, 2), (6, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1), (6, 3), (5, 2), (4, 2), (1, 1), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 3), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 2), (6, 3), (0, 1), (5, 2), (4, 2), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (6, 3), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 3), (1, 1), (5, 2), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (6, 3), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (6, 3), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (5, 1), (6, 3), (2, 1), (1, 1), (0, 1), (5, 2), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (5, 1), (6, 3), (5, 2), (0, 1), (4, 2), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (5, 1), (1, 1), (6, 3), (5, 2), (3, 1), (2, 1), (1, 1), (4, 2), (0, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(7, 2), (6, 2), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1254 : Vector Nat 14 := #v[0, 142, 115, 104, 115, 106, 108, 104, 106, 108, 110, 110, 40, 40]

private theorem bfs1254 : bfsCheck 14 (adjData adj1254) (witnessData witness1254) = true := Eq.refl true

private theorem scores1254 : scoresCheck 14 6 (witnessData witness1254) scaled1254.toList = true := Eq.refl true

private theorem margin1254 : marginCheck 14 (adjData adj1254) scaled1254.toList = true := Eq.refl true

private def vertices1254 : Vector code1254.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1254.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1254.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1254.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1254.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1254.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1254.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1254.extra 1))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1254.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1254.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1254.extra 4))⟩]

private def edges1254 : List (code1254.Vertex × code1254.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1254.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1254.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1254.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1254.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1254.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1254.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1254.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1254.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1254.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1254.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1254.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1254.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1254.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1254.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1254.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1254.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1254.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1254.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1254.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1254.extra 4))⟩, Sum.inl 3)]

private theorem increasing1254 : MostafaCompact.increasing (vertices1254.toList.map (vertexKey code1254)) = true := Eq.refl true

private theorem verticesChecked1254 : (letI := codeOrder code1254; vertexVector code1254.Vertex) = vertices1254 :=
  vertexVector_of_increasing code1254 vertices1254 increasing1254

private theorem edgesChecked1254 : ((orderedEdges code1254) == edges1254) = true := Eq.refl true

private theorem adjRaw1254 : ((predecessorsFrom code1254 vertices1254 edges1254).toList == adj1254.toList) = true := Eq.refl true

private theorem adjChecked1254 : (letI := codeOrder code1254; indexedPredecessors code1254.graph) = adj1254 := by
  rw [← predecessorsFrom_eq, verticesChecked1254, beq_iff_eq.mp edgesChecked1254]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1254)

private theorem serial1254 : serialCode code1254 = [16, 292, 308, 561, 561] := Eq.refl [16, 292, 308, 561, 561]

private theorem decoded1254 : decodeKey 4 [16, 292, 308, 561, 561] = some code1254 := by
  rw [← serial1254]
  exact decodeKey_serial code1254 (by decide) (by decide +kernel)

private def code1255 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 0, 9].get⟩

private def adj1255 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5], [2, 3, 13], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1255 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(8, 2), (7, 2), (6, 2), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1255 : Vector Nat 14 := #v[0, 24, 44, 47, 47, 41, 35, 29, 23, 20, 23, 29, 35, 41]

private theorem bfs1255 : bfsCheck 14 (adjData adj1255) (witnessData witness1255) = true := Eq.refl true

private theorem scores1255 : scoresCheck 14 2 (witnessData witness1255) scaled1255.toList = true := Eq.refl true

private theorem margin1255 : marginCheck 14 (adjData adj1255) scaled1255.toList = true := Eq.refl true

private def vertices1255 : Vector code1255.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1255.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1255.extra 4))⟩]

private def edges1255 : List (code1255.Vertex × code1255.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1255.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1255.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1255.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1255.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1255.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1255.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1255.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1255.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1255.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1255.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1255.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1255.extra 4))⟩, Sum.inl 3)]

private theorem increasing1255 : MostafaCompact.increasing (vertices1255.toList.map (vertexKey code1255)) = true := Eq.refl true

private theorem verticesChecked1255 : (letI := codeOrder code1255; vertexVector code1255.Vertex) = vertices1255 :=
  vertexVector_of_increasing code1255 vertices1255 increasing1255

private theorem edgesChecked1255 : ((orderedEdges code1255) == edges1255) = true := Eq.refl true

private theorem adjRaw1255 : ((predecessorsFrom code1255 vertices1255 edges1255).toList == adj1255.toList) = true := Eq.refl true

private theorem adjChecked1255 : (letI := codeOrder code1255; indexedPredecessors code1255.graph) = adj1255 := by
  rw [← predecessorsFrom_eq, verticesChecked1255, beq_iff_eq.mp edgesChecked1255]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1255)

private theorem serial1255 : serialCode code1255 = [17, 288, 304, 560, 569] := Eq.refl [17, 288, 304, 560, 569]

private theorem decoded1255 : decodeKey 4 [17, 288, 304, 560, 569] = some code1255 := by
  rw [← serial1255]
  exact decodeKey_serial code1255 (by decide) (by decide +kernel)

private def code1256 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 1, 8].get⟩

private def adj1256 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6], [2, 5, 13], [3, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1256 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1256 : Vector Nat 14 := #v[0, 24, 54, 47, 47, 10, 38, 32, 26, 20, 20, 26, 32, 38]

private theorem bfs1256 : bfsCheck 14 (adjData adj1256) (witnessData witness1256) = true := Eq.refl true

private theorem scores1256 : scoresCheck 14 2 (witnessData witness1256) scaled1256.toList = true := Eq.refl true

private theorem margin1256 : marginCheck 14 (adjData adj1256) scaled1256.toList = true := Eq.refl true

private def vertices1256 : Vector code1256.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1256.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1256.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1256.extra 4))⟩]

private def edges1256 : List (code1256.Vertex × code1256.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1256.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1256.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1256.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1256.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1256.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1256.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1256.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1256.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1256.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1256.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1256.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1256.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1256.extra 4))⟩, Sum.inl 3)]

private theorem increasing1256 : MostafaCompact.increasing (vertices1256.toList.map (vertexKey code1256)) = true := Eq.refl true

private theorem verticesChecked1256 : (letI := codeOrder code1256; vertexVector code1256.Vertex) = vertices1256 :=
  vertexVector_of_increasing code1256 vertices1256 increasing1256

private theorem edgesChecked1256 : ((orderedEdges code1256) == edges1256) = true := Eq.refl true

private theorem adjRaw1256 : ((predecessorsFrom code1256 vertices1256 edges1256).toList == adj1256.toList) = true := Eq.refl true

private theorem adjChecked1256 : (letI := codeOrder code1256; indexedPredecessors code1256.graph) = adj1256 := by
  rw [← predecessorsFrom_eq, verticesChecked1256, beq_iff_eq.mp edgesChecked1256]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1256)

private theorem serial1256 : serialCode code1256 = [17, 288, 304, 561, 568] := Eq.refl [17, 288, 304, 561, 568]

private theorem decoded1256 : decodeKey 4 [17, 288, 304, 561, 568] = some code1256 := by
  rw [← serial1256]
  exact decodeKey_serial code1256 (by decide) (by decide +kernel)

private def code1257 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 2, 7].get⟩

private def adj1257 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 6, 13], [3, 6], [4, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1257 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1257 : Vector Nat 14 := #v[0, 24, 60, 50, 50, 8, 8, 36, 28, 20, 16, 20, 28, 36]

private theorem bfs1257 : bfsCheck 14 (adjData adj1257) (witnessData witness1257) = true := Eq.refl true

private theorem scores1257 : scoresCheck 14 2 (witnessData witness1257) scaled1257.toList = true := Eq.refl true

private theorem margin1257 : marginCheck 14 (adjData adj1257) scaled1257.toList = true := Eq.refl true

private def vertices1257 : Vector code1257.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1257.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1257.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1257.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1257.extra 4))⟩]

private def edges1257 : List (code1257.Vertex × code1257.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1257.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1257.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1257.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1257.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1257.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1257.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1257.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1257.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1257.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1257.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1257.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1257.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1257.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1257.extra 4))⟩, Sum.inl 3)]

private theorem increasing1257 : MostafaCompact.increasing (vertices1257.toList.map (vertexKey code1257)) = true := Eq.refl true

private theorem verticesChecked1257 : (letI := codeOrder code1257; vertexVector code1257.Vertex) = vertices1257 :=
  vertexVector_of_increasing code1257 vertices1257 increasing1257

private theorem edgesChecked1257 : ((orderedEdges code1257) == edges1257) = true := Eq.refl true

private theorem adjRaw1257 : ((predecessorsFrom code1257 vertices1257 edges1257).toList == adj1257.toList) = true := Eq.refl true

private theorem adjChecked1257 : (letI := codeOrder code1257; indexedPredecessors code1257.graph) = adj1257 := by
  rw [← predecessorsFrom_eq, verticesChecked1257, beq_iff_eq.mp edgesChecked1257]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1257)

private theorem serial1257 : serialCode code1257 = [17, 288, 304, 562, 567] := Eq.refl [17, 288, 304, 562, 567]

private theorem decoded1257 : decodeKey 4 [17, 288, 304, 562, 567] = some code1257 := by
  rw [← serial1257]
  exact decodeKey_serial code1257 (by decide) (by decide +kernel)

private def code1258 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 3, 6].get⟩

private def adj1258 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 7, 13], [3, 6], [5, 7], [4, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1258 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1258 : Vector Nat 14 := #v[0, 24, 62, 54, 54, 14, 8, 14, 32, 22, 14, 14, 22, 32]

private theorem bfs1258 : bfsCheck 14 (adjData adj1258) (witnessData witness1258) = true := Eq.refl true

private theorem scores1258 : scoresCheck 14 2 (witnessData witness1258) scaled1258.toList = true := Eq.refl true

private theorem margin1258 : marginCheck 14 (adjData adj1258) scaled1258.toList = true := Eq.refl true

private def vertices1258 : Vector code1258.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1258.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1258.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1258.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1258.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1258.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1258.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1258.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1258.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1258.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1258.extra 4))⟩]

private def edges1258 : List (code1258.Vertex × code1258.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1258.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1258.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1258.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1258.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1258.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1258.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1258.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1258.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1258.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1258.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1258.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1258.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1258.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1258.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1258.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1258.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1258.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1258.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1258.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1258.extra 4))⟩, Sum.inl 3)]

private theorem increasing1258 : MostafaCompact.increasing (vertices1258.toList.map (vertexKey code1258)) = true := Eq.refl true

private theorem verticesChecked1258 : (letI := codeOrder code1258; vertexVector code1258.Vertex) = vertices1258 :=
  vertexVector_of_increasing code1258 vertices1258 increasing1258

private theorem edgesChecked1258 : ((orderedEdges code1258) == edges1258) = true := Eq.refl true

private theorem adjRaw1258 : ((predecessorsFrom code1258 vertices1258 edges1258).toList == adj1258.toList) = true := Eq.refl true

private theorem adjChecked1258 : (letI := codeOrder code1258; indexedPredecessors code1258.graph) = adj1258 := by
  rw [← predecessorsFrom_eq, verticesChecked1258, beq_iff_eq.mp edgesChecked1258]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1258)

private theorem serial1258 : serialCode code1258 = [17, 288, 304, 563, 566] := Eq.refl [17, 288, 304, 563, 566]

private theorem decoded1258 : decodeKey 4 [17, 288, 304, 563, 566] = some code1258 := by
  rw [← serial1258]
  exact decodeKey_serial code1258 (by decide) (by decide +kernel)

private def code1259 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 4, 5].get⟩

private def adj1259 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 9], [2, 8, 13], [3, 6], [5, 7], [6, 8], [4, 7], [3, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1259 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1259 : Vector Nat 14 := #v[0, 24, 63, 56, 56, 20, 10, 10, 20, 27, 16, 11, 16, 27]

private theorem bfs1259 : bfsCheck 14 (adjData adj1259) (witnessData witness1259) = true := Eq.refl true

private theorem scores1259 : scoresCheck 14 2 (witnessData witness1259) scaled1259.toList = true := Eq.refl true

private theorem margin1259 : marginCheck 14 (adjData adj1259) scaled1259.toList = true := Eq.refl true

private def vertices1259 : Vector code1259.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1259.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1259.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1259.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1259.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1259.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1259.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1259.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1259.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1259.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1259.extra 4))⟩]

private def edges1259 : List (code1259.Vertex × code1259.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1259.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1259.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1259.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1259.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1259.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1259.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1259.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1259.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1259.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1259.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1259.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1259.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1259.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1259.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1259.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1259.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1259.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1259.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1259.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1259.extra 4))⟩, Sum.inl 3)]

private theorem increasing1259 : MostafaCompact.increasing (vertices1259.toList.map (vertexKey code1259)) = true := Eq.refl true

private theorem verticesChecked1259 : (letI := codeOrder code1259; vertexVector code1259.Vertex) = vertices1259 :=
  vertexVector_of_increasing code1259 vertices1259 increasing1259

private theorem edgesChecked1259 : ((orderedEdges code1259) == edges1259) = true := Eq.refl true

private theorem adjRaw1259 : ((predecessorsFrom code1259 vertices1259 edges1259).toList == adj1259.toList) = true := Eq.refl true

private theorem adjChecked1259 : (letI := codeOrder code1259; indexedPredecessors code1259.graph) = adj1259 := by
  rw [← predecessorsFrom_eq, verticesChecked1259, beq_iff_eq.mp edgesChecked1259]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1259)

private theorem serial1259 : serialCode code1259 = [17, 288, 304, 564, 565] := Eq.refl [17, 288, 304, 564, 565]

private theorem decoded1259 : decodeKey 4 [17, 288, 304, 564, 565] = some code1259 := by
  rw [← serial1259]
  exact decodeKey_serial code1259 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1248).take 12 = [[16, 291, 307, 562, 562], [16, 291, 308, 560, 563], [16, 291, 308, 561, 562], [16, 291, 309, 560, 562], [16, 291, 309, 561, 561], [16, 292, 308, 560, 562], [16, 292, 308, 561, 561], [17, 288, 304, 560, 569], [17, 288, 304, 561, 568], [17, 288, 304, 562, 567], [17, 288, 304, 563, 566], [17, 288, 304, 564, 565]] :=
  Eq.refl [[16, 291, 307, 562, 562], [16, 291, 308, 560, 563], [16, 291, 308, 561, 562], [16, 291, 309, 560, 562], [16, 291, 309, 561, 561], [16, 292, 308, 560, 562], [16, 292, 308, 561, 561], [17, 288, 304, 560, 569], [17, 288, 304, 561, 568], [17, 288, 304, 562, 567], [17, 288, 304, 563, 566], [17, 288, 304, 564, 565]]

theorem slice1248 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1248 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1248 (MostafaFinal.strict_of_compact code1248 adj1248 witness1248
    scaled1248 2 adjChecked1248.symm bfs1248 scores1248 margin1248)
  (scoresOn_cons decoded1249 (MostafaFinal.strict_of_compact code1249 adj1249 witness1249
    scaled1249 2 adjChecked1249.symm bfs1249 scores1249 margin1249)
  (scoresOn_cons decoded1250 (MostafaFinal.strict_of_compact code1250 adj1250 witness1250
    scaled1250 2 adjChecked1250.symm bfs1250 scores1250 margin1250)
  (scoresOn_cons decoded1251 (MostafaFinal.strict_of_compact code1251 adj1251 witness1251
    scaled1251 2 adjChecked1251.symm bfs1251 scores1251 margin1251)
  (scoresOn_cons decoded1252 (MostafaFinal.strict_of_compact code1252 adj1252 witness1252
    scaled1252 6 adjChecked1252.symm bfs1252 scores1252 margin1252)
  (scoresOn_cons decoded1253 (MostafaFinal.strict_of_compact code1253 adj1253 witness1253
    scaled1253 2 adjChecked1253.symm bfs1253 scores1253 margin1253)
  (scoresOn_cons decoded1254 (MostafaFinal.strict_of_compact code1254 adj1254 witness1254
    scaled1254 6 adjChecked1254.symm bfs1254 scores1254 margin1254)
  (scoresOn_cons decoded1255 (MostafaFinal.strict_of_compact code1255 adj1255 witness1255
    scaled1255 2 adjChecked1255.symm bfs1255 scores1255 margin1255)
  (scoresOn_cons decoded1256 (MostafaFinal.strict_of_compact code1256 adj1256 witness1256
    scaled1256 2 adjChecked1256.symm bfs1256 scores1256 margin1256)
  (scoresOn_cons decoded1257 (MostafaFinal.strict_of_compact code1257 adj1257 witness1257
    scaled1257 2 adjChecked1257.symm bfs1257 scores1257 margin1257)
  (scoresOn_cons decoded1258 (MostafaFinal.strict_of_compact code1258 adj1258 witness1258
    scaled1258 2 adjChecked1258.symm bfs1258 scores1258 margin1258)
  (scoresOn_cons decoded1259 (MostafaFinal.strict_of_compact code1259 adj1259 witness1259
    scaled1259 2 adjChecked1259.symm bfs1259 scores1259 margin1259)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1248N12
