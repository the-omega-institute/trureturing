/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1308N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1308 through 1319. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1308N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1308 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 4, 1, 2].get⟩

private def adj1308 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [6, 11, 12], [2, 6], [10, 11, 13], [3, 4], [2, 8], [7, 9], [8, 10], [5, 9], [3, 5], [3, 13], [5, 12]]

private def witness1308 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1308 : Vector Nat 14 := #v[0, 24, 62, 46, 44, 32, 44, 30, 28, 28, 28, 18, 12, 8]

private theorem bfs1308 : bfsCheck 14 (adjData adj1308) (witnessData witness1308) = true := Eq.refl true

private theorem scores1308 : scoresCheck 14 2 (witnessData witness1308) scaled1308.toList = true := Eq.refl true

private theorem margin1308 : marginCheck 14 (adjData adj1308) scaled1308.toList = true := Eq.refl true

private def vertices1308 : Vector code1308.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1308.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1308.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1308.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1308.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1308.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1308.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1308.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1308.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1308.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1308.extra 4))⟩]

private def edges1308 : List (code1308.Vertex × code1308.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1308.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1308.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1308.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1308.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1308.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1308.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1308.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1308.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1308.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1308.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1308.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1308.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1308.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1308.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1308.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1308.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1308.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1308.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1308.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1308.extra 4))⟩, Sum.inl 3)]

private theorem increasing1308 : MostafaCompact.increasing (vertices1308.toList.map (vertexKey code1308)) = true := Eq.refl true

private theorem verticesChecked1308 : (letI := codeOrder code1308; vertexVector code1308.Vertex) = vertices1308 :=
  vertexVector_of_increasing code1308 vertices1308 increasing1308

private theorem edgesChecked1308 : ((orderedEdges code1308) == edges1308) = true := Eq.refl true

private theorem adjRaw1308 : ((predecessorsFrom code1308 vertices1308 edges1308).toList == adj1308.toList) = true := Eq.refl true

private theorem adjChecked1308 : (letI := codeOrder code1308; indexedPredecessors code1308.graph) = adj1308 := by
  rw [← predecessorsFrom_eq, verticesChecked1308, beq_iff_eq.mp edgesChecked1308]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1308)

private theorem serial1308 : serialCode code1308 = [17, 290, 308, 561, 562] := Eq.refl [17, 290, 308, 561, 562]

private theorem decoded1308 : decodeKey 4 [17, 290, 308, 561, 562] = some code1308 := by
  rw [← serial1308]
  exact decodeKey_serial code1308 (by decide) (by decide +kernel)

private def code1309 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 5, 0, 2].get⟩

private def adj1309 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 12], [2, 6], [3, 11, 13], [3, 4], [2, 8], [7, 9], [8, 10], [9, 11], [5, 10], [3, 13], [5, 12]]

private def witness1309 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 3), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (6, 3), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1309 : Vector Nat 14 := #v[0, 72, 192, 152, 138, 122, 138, 92, 80, 78, 78, 84, 20, 14]

private theorem bfs1309 : bfsCheck 14 (adjData adj1309) (witnessData witness1309) = true := Eq.refl true

private theorem scores1309 : scoresCheck 14 6 (witnessData witness1309) scaled1309.toList = true := Eq.refl true

private theorem margin1309 : marginCheck 14 (adjData adj1309) scaled1309.toList = true := Eq.refl true

private def vertices1309 : Vector code1309.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1309.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1309.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1309.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1309.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1309.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1309.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1309.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1309.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1309.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1309.extra 4))⟩]

private def edges1309 : List (code1309.Vertex × code1309.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1309.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1309.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1309.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1309.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1309.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1309.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1309.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1309.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1309.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1309.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1309.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1309.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1309.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1309.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1309.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1309.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1309.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1309.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1309.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1309.extra 4))⟩, Sum.inl 3)]

private theorem increasing1309 : MostafaCompact.increasing (vertices1309.toList.map (vertexKey code1309)) = true := Eq.refl true

private theorem verticesChecked1309 : (letI := codeOrder code1309; vertexVector code1309.Vertex) = vertices1309 :=
  vertexVector_of_increasing code1309 vertices1309 increasing1309

private theorem edgesChecked1309 : ((orderedEdges code1309) == edges1309) = true := Eq.refl true

private theorem adjRaw1309 : ((predecessorsFrom code1309 vertices1309 edges1309).toList == adj1309.toList) = true := Eq.refl true

private theorem adjChecked1309 : (letI := codeOrder code1309; indexedPredecessors code1309.graph) = adj1309 := by
  rw [← predecessorsFrom_eq, verticesChecked1309, beq_iff_eq.mp edgesChecked1309]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1309)

private theorem serial1309 : serialCode code1309 = [17, 290, 309, 560, 562] := Eq.refl [17, 290, 309, 560, 562]

private theorem decoded1309 : decodeKey 4 [17, 290, 309, 560, 562] = some code1309 := by
  rw [← serial1309]
  exact decodeKey_serial code1309 (by decide) (by decide +kernel)

private def code1310 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 5, 1, 1].get⟩

private def adj1310 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [6, 11, 13], [2, 6], [11, 12, 13], [3, 4], [2, 8], [7, 9], [8, 10], [9, 12], [3, 5], [5, 10], [3, 5]]

private def witness1310 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (5, 1), (5, 2), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 2), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (5, 1), (5, 2), (2, 1), (4, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (5, 1), (2, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(7, 1), (6, 1), (5, 1), (3, 2), (5, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1310 : Vector Nat 14 := #v[0, 24, 66, 41, 44, 29, 42, 36, 32, 30, 28, 12, 26, 12]

private theorem bfs1310 : bfsCheck 14 (adjData adj1310) (witnessData witness1310) = true := Eq.refl true

private theorem scores1310 : scoresCheck 14 2 (witnessData witness1310) scaled1310.toList = true := Eq.refl true

private theorem margin1310 : marginCheck 14 (adjData adj1310) scaled1310.toList = true := Eq.refl true

private def vertices1310 : Vector code1310.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1310.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1310.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1310.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1310.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1310.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1310.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1310.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1310.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1310.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1310.extra 4))⟩]

private def edges1310 : List (code1310.Vertex × code1310.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1310.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1310.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1310.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1310.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1310.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1310.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1310.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1310.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1310.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1310.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1310.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1310.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1310.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1310.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1310.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1310.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1310.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1310.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1310.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1310.extra 4))⟩, Sum.inl 3)]

private theorem increasing1310 : MostafaCompact.increasing (vertices1310.toList.map (vertexKey code1310)) = true := Eq.refl true

private theorem verticesChecked1310 : (letI := codeOrder code1310; vertexVector code1310.Vertex) = vertices1310 :=
  vertexVector_of_increasing code1310 vertices1310 increasing1310

private theorem edgesChecked1310 : ((orderedEdges code1310) == edges1310) = true := Eq.refl true

private theorem adjRaw1310 : ((predecessorsFrom code1310 vertices1310 edges1310).toList == adj1310.toList) = true := Eq.refl true

private theorem adjChecked1310 : (letI := codeOrder code1310; indexedPredecessors code1310.graph) = adj1310 := by
  rw [← predecessorsFrom_eq, verticesChecked1310, beq_iff_eq.mp edgesChecked1310]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1310)

private theorem serial1310 : serialCode code1310 = [17, 290, 309, 561, 561] := Eq.refl [17, 290, 309, 561, 561]

private theorem decoded1310 : decodeKey 4 [17, 290, 309, 561, 561] = some code1310 := by
  rw [← serial1310]
  exact decodeKey_serial code1310 (by decide) (by decide +kernel)

private def code1311 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 3, 0, 3].get⟩

private def adj1311 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 11], [2, 6], [3, 10, 13], [4, 7], [3, 6], [2, 9], [8, 10], [5, 9], [3, 12], [11, 13], [5, 12]]

private def witness1311 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1311 : Vector Nat 14 := #v[0, 24, 56, 47, 33, 47, 35, 37, 33, 35, 37, 11, 2, 11]

private theorem bfs1311 : bfsCheck 14 (adjData adj1311) (witnessData witness1311) = true := Eq.refl true

private theorem scores1311 : scoresCheck 14 2 (witnessData witness1311) scaled1311.toList = true := Eq.refl true

private theorem margin1311 : marginCheck 14 (adjData adj1311) scaled1311.toList = true := Eq.refl true

private def vertices1311 : Vector code1311.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1311.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1311.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1311.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1311.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1311.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1311.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1311.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1311.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1311.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1311.extra 4))⟩]

private def edges1311 : List (code1311.Vertex × code1311.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1311.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1311.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1311.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1311.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1311.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1311.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1311.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1311.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1311.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1311.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1311.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1311.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1311.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1311.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1311.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1311.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1311.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1311.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1311.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1311.extra 4))⟩, Sum.inl 3)]

private theorem increasing1311 : MostafaCompact.increasing (vertices1311.toList.map (vertexKey code1311)) = true := Eq.refl true

private theorem verticesChecked1311 : (letI := codeOrder code1311; vertexVector code1311.Vertex) = vertices1311 :=
  vertexVector_of_increasing code1311 vertices1311 increasing1311

private theorem edgesChecked1311 : ((orderedEdges code1311) == edges1311) = true := Eq.refl true

private theorem adjRaw1311 : ((predecessorsFrom code1311 vertices1311 edges1311).toList == adj1311.toList) = true := Eq.refl true

private theorem adjChecked1311 : (letI := codeOrder code1311; indexedPredecessors code1311.graph) = adj1311 := by
  rw [← predecessorsFrom_eq, verticesChecked1311, beq_iff_eq.mp edgesChecked1311]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1311)

private theorem serial1311 : serialCode code1311 = [17, 291, 307, 560, 563] := Eq.refl [17, 291, 307, 560, 563]

private theorem decoded1311 : decodeKey 4 [17, 291, 307, 560, 563] = some code1311 := by
  rw [← serial1311]
  exact decodeKey_serial code1311 (by decide) (by decide +kernel)

private def code1312 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 3, 1, 2].get⟩

private def adj1312 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 8], [7, 11, 12], [2, 6], [10, 11, 13], [4, 7], [3, 6], [2, 9], [8, 10], [5, 9], [3, 5], [3, 13], [5, 12]]

private def witness1312 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 2), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 2), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 2), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1312 : Vector Nat 14 := #v[0, 24, 60, 38, 36, 38, 36, 36, 36, 36, 36, 16, 8, 8]

private theorem bfs1312 : bfsCheck 14 (adjData adj1312) (witnessData witness1312) = true := Eq.refl true

private theorem scores1312 : scoresCheck 14 2 (witnessData witness1312) scaled1312.toList = true := Eq.refl true

private theorem margin1312 : marginCheck 14 (adjData adj1312) scaled1312.toList = true := Eq.refl true

private def vertices1312 : Vector code1312.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1312.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1312.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1312.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1312.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1312.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1312.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1312.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1312.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1312.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1312.extra 4))⟩]

private def edges1312 : List (code1312.Vertex × code1312.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1312.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1312.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1312.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1312.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1312.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1312.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1312.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1312.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1312.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1312.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1312.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1312.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1312.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1312.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1312.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1312.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1312.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1312.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1312.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1312.extra 4))⟩, Sum.inl 3)]

private theorem increasing1312 : MostafaCompact.increasing (vertices1312.toList.map (vertexKey code1312)) = true := Eq.refl true

private theorem verticesChecked1312 : (letI := codeOrder code1312; vertexVector code1312.Vertex) = vertices1312 :=
  vertexVector_of_increasing code1312 vertices1312 increasing1312

private theorem edgesChecked1312 : ((orderedEdges code1312) == edges1312) = true := Eq.refl true

private theorem adjRaw1312 : ((predecessorsFrom code1312 vertices1312 edges1312).toList == adj1312.toList) = true := Eq.refl true

private theorem adjChecked1312 : (letI := codeOrder code1312; indexedPredecessors code1312.graph) = adj1312 := by
  rw [← predecessorsFrom_eq, verticesChecked1312, beq_iff_eq.mp edgesChecked1312]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1312)

private theorem serial1312 : serialCode code1312 = [17, 291, 307, 561, 562] := Eq.refl [17, 291, 307, 561, 562]

private theorem decoded1312 : decodeKey 4 [17, 291, 307, 561, 562] = some code1312 := by
  rw [← serial1312]
  exact decodeKey_serial code1312 (by decide) (by decide +kernel)

private def code1313 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 4, 0, 2].get⟩

private def adj1313 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 12], [2, 6], [3, 11, 13], [4, 7], [3, 6], [2, 9], [8, 10], [9, 11], [5, 10], [3, 13], [5, 12]]

private def witness1313 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (7, 2), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 3), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 2), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (6, 3), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 3), (7, 3), (6, 3), (2, 2), (5, 2), (1, 1), (4, 2), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1313 : Vector Nat 14 := #v[0, 72, 182, 136, 122, 118, 122, 122, 96, 94, 94, 94, 18, 14]

private theorem bfs1313 : bfsCheck 14 (adjData adj1313) (witnessData witness1313) = true := Eq.refl true

private theorem scores1313 : scoresCheck 14 6 (witnessData witness1313) scaled1313.toList = true := Eq.refl true

private theorem margin1313 : marginCheck 14 (adjData adj1313) scaled1313.toList = true := Eq.refl true

private def vertices1313 : Vector code1313.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1313.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1313.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1313.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1313.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1313.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1313.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1313.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1313.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1313.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1313.extra 4))⟩]

private def edges1313 : List (code1313.Vertex × code1313.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1313.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1313.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1313.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1313.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1313.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1313.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1313.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1313.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1313.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1313.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1313.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1313.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1313.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1313.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1313.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1313.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1313.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1313.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1313.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1313.extra 4))⟩, Sum.inl 3)]

private theorem increasing1313 : MostafaCompact.increasing (vertices1313.toList.map (vertexKey code1313)) = true := Eq.refl true

private theorem verticesChecked1313 : (letI := codeOrder code1313; vertexVector code1313.Vertex) = vertices1313 :=
  vertexVector_of_increasing code1313 vertices1313 increasing1313

private theorem edgesChecked1313 : ((orderedEdges code1313) == edges1313) = true := Eq.refl true

private theorem adjRaw1313 : ((predecessorsFrom code1313 vertices1313 edges1313).toList == adj1313.toList) = true := Eq.refl true

private theorem adjChecked1313 : (letI := codeOrder code1313; indexedPredecessors code1313.graph) = adj1313 := by
  rw [← predecessorsFrom_eq, verticesChecked1313, beq_iff_eq.mp edgesChecked1313]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1313)

private theorem serial1313 : serialCode code1313 = [17, 291, 308, 560, 562] := Eq.refl [17, 291, 308, 560, 562]

private theorem decoded1313 : decodeKey 4 [17, 291, 308, 560, 562] = some code1313 := by
  rw [← serial1313]
  exact decodeKey_serial code1313 (by decide) (by decide +kernel)

private def code1314 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 4, 1, 1].get⟩

private def adj1314 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 8], [7, 12, 13], [2, 6], [11, 12, 13], [4, 7], [3, 6], [2, 9], [8, 10], [9, 11], [5, 10], [3, 5], [3, 5]]

private def witness1314 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (5, 1), (5, 2), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 2), (5, 2), (0, 1), (4, 2), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 2), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 2), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (5, 1), (1, 1), (5, 2), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1314 : Vector Nat 14 := #v[0, 24, 64, 37, 42, 29, 40, 38, 36, 34, 32, 30, 10, 10]

private theorem bfs1314 : bfsCheck 14 (adjData adj1314) (witnessData witness1314) = true := Eq.refl true

private theorem scores1314 : scoresCheck 14 2 (witnessData witness1314) scaled1314.toList = true := Eq.refl true

private theorem margin1314 : marginCheck 14 (adjData adj1314) scaled1314.toList = true := Eq.refl true

private def vertices1314 : Vector code1314.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1314.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1314.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1314.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1314.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1314.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1314.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1314.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1314.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1314.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1314.extra 4))⟩]

private def edges1314 : List (code1314.Vertex × code1314.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1314.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1314.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1314.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1314.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1314.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1314.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1314.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1314.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1314.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1314.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1314.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1314.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1314.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1314.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1314.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1314.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1314.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1314.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1314.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1314.extra 4))⟩, Sum.inl 3)]

private theorem increasing1314 : MostafaCompact.increasing (vertices1314.toList.map (vertexKey code1314)) = true := Eq.refl true

private theorem verticesChecked1314 : (letI := codeOrder code1314; vertexVector code1314.Vertex) = vertices1314 :=
  vertexVector_of_increasing code1314 vertices1314 increasing1314

private theorem edgesChecked1314 : ((orderedEdges code1314) == edges1314) = true := Eq.refl true

private theorem adjRaw1314 : ((predecessorsFrom code1314 vertices1314 edges1314).toList == adj1314.toList) = true := Eq.refl true

private theorem adjChecked1314 : (letI := codeOrder code1314; indexedPredecessors code1314.graph) = adj1314 := by
  rw [← predecessorsFrom_eq, verticesChecked1314, beq_iff_eq.mp edgesChecked1314]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1314)

private theorem serial1314 : serialCode code1314 = [17, 291, 308, 561, 561] := Eq.refl [17, 291, 308, 561, 561]

private theorem decoded1314 : decodeKey 4 [17, 291, 308, 561, 561] = some code1314 := by
  rw [← serial1314]
  exact decodeKey_serial code1314 (by decide) (by decide +kernel)

private def code1315 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 0, 8].get⟩

private def adj1315 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6], [2, 4, 13], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1315 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (5, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1315 : Vector Nat 14 := #v[0, 24, 60, 44, 48, 48, 40, 32, 24, 16, 16, 24, 32, 40]

private theorem bfs1315 : bfsCheck 14 (adjData adj1315) (witnessData witness1315) = true := Eq.refl true

private theorem scores1315 : scoresCheck 14 2 (witnessData witness1315) scaled1315.toList = true := Eq.refl true

private theorem margin1315 : marginCheck 14 (adjData adj1315) scaled1315.toList = true := Eq.refl true

private def vertices1315 : Vector code1315.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1315.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1315.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1315.extra 4))⟩]

private def edges1315 : List (code1315.Vertex × code1315.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1315.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1315.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1315.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1315.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1315.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1315.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1315.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1315.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1315.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1315.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1315.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1315.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1315.extra 4))⟩, Sum.inl 3)]

private theorem increasing1315 : MostafaCompact.increasing (vertices1315.toList.map (vertexKey code1315)) = true := Eq.refl true

private theorem verticesChecked1315 : (letI := codeOrder code1315; vertexVector code1315.Vertex) = vertices1315 :=
  vertexVector_of_increasing code1315 vertices1315 increasing1315

private theorem edgesChecked1315 : ((orderedEdges code1315) == edges1315) = true := Eq.refl true

private theorem adjRaw1315 : ((predecessorsFrom code1315 vertices1315 edges1315).toList == adj1315.toList) = true := Eq.refl true

private theorem adjChecked1315 : (letI := codeOrder code1315; indexedPredecessors code1315.graph) = adj1315 := by
  rw [← predecessorsFrom_eq, verticesChecked1315, beq_iff_eq.mp edgesChecked1315]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1315)

private theorem serial1315 : serialCode code1315 = [18, 288, 304, 560, 568] := Eq.refl [18, 288, 304, 560, 568]

private theorem decoded1315 : decodeKey 4 [18, 288, 304, 560, 568] = some code1315 := by
  rw [← serial1315]
  exact decodeKey_serial code1315 (by decide) (by decide +kernel)

private def code1316 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 1, 7].get⟩

private def adj1316 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7], [2, 6, 13], [4, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1316 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (5, 3), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 1), (4, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 3), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (2, 1), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1316 : Vector Nat 14 := #v[0, 72, 206, 132, 147, 147, 26, 109, 83, 57, 44, 57, 83, 109]

private theorem bfs1316 : bfsCheck 14 (adjData adj1316) (witnessData witness1316) = true := Eq.refl true

private theorem scores1316 : scoresCheck 14 6 (witnessData witness1316) scaled1316.toList = true := Eq.refl true

private theorem margin1316 : marginCheck 14 (adjData adj1316) scaled1316.toList = true := Eq.refl true

private def vertices1316 : Vector code1316.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1316.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1316.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1316.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1316.extra 4))⟩]

private def edges1316 : List (code1316.Vertex × code1316.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1316.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1316.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1316.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1316.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1316.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1316.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1316.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1316.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1316.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1316.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1316.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1316.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1316.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1316.extra 4))⟩, Sum.inl 3)]

private theorem increasing1316 : MostafaCompact.increasing (vertices1316.toList.map (vertexKey code1316)) = true := Eq.refl true

private theorem verticesChecked1316 : (letI := codeOrder code1316; vertexVector code1316.Vertex) = vertices1316 :=
  vertexVector_of_increasing code1316 vertices1316 increasing1316

private theorem edgesChecked1316 : ((orderedEdges code1316) == edges1316) = true := Eq.refl true

private theorem adjRaw1316 : ((predecessorsFrom code1316 vertices1316 edges1316).toList == adj1316.toList) = true := Eq.refl true

private theorem adjChecked1316 : (letI := codeOrder code1316; indexedPredecessors code1316.graph) = adj1316 := by
  rw [← predecessorsFrom_eq, verticesChecked1316, beq_iff_eq.mp edgesChecked1316]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1316)

private theorem serial1316 : serialCode code1316 = [18, 288, 304, 561, 567] := Eq.refl [18, 288, 304, 561, 567]

private theorem decoded1316 : decodeKey 4 [18, 288, 304, 561, 567] = some code1316 := by
  rw [← serial1316]
  exact decodeKey_serial code1316 (by decide) (by decide +kernel)

private def code1317 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 2, 6].get⟩

private def adj1317 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 7, 13], [4, 7], [5, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1317 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1317 : Vector Nat 14 := #v[0, 24, 72, 44, 50, 50, 7, 7, 32, 22, 13, 13, 22, 32]

private theorem bfs1317 : bfsCheck 14 (adjData adj1317) (witnessData witness1317) = true := Eq.refl true

private theorem scores1317 : scoresCheck 14 2 (witnessData witness1317) scaled1317.toList = true := Eq.refl true

private theorem margin1317 : marginCheck 14 (adjData adj1317) scaled1317.toList = true := Eq.refl true

private def vertices1317 : Vector code1317.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1317.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1317.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1317.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1317.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1317.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1317.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1317.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1317.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1317.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1317.extra 4))⟩]

private def edges1317 : List (code1317.Vertex × code1317.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1317.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1317.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1317.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1317.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1317.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1317.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1317.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1317.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1317.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1317.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1317.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1317.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1317.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1317.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1317.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1317.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1317.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1317.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1317.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1317.extra 4))⟩, Sum.inl 3)]

private theorem increasing1317 : MostafaCompact.increasing (vertices1317.toList.map (vertexKey code1317)) = true := Eq.refl true

private theorem verticesChecked1317 : (letI := codeOrder code1317; vertexVector code1317.Vertex) = vertices1317 :=
  vertexVector_of_increasing code1317 vertices1317 increasing1317

private theorem edgesChecked1317 : ((orderedEdges code1317) == edges1317) = true := Eq.refl true

private theorem adjRaw1317 : ((predecessorsFrom code1317 vertices1317 edges1317).toList == adj1317.toList) = true := Eq.refl true

private theorem adjChecked1317 : (letI := codeOrder code1317; indexedPredecessors code1317.graph) = adj1317 := by
  rw [← predecessorsFrom_eq, verticesChecked1317, beq_iff_eq.mp edgesChecked1317]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1317)

private theorem serial1317 : serialCode code1317 = [18, 288, 304, 562, 566] := Eq.refl [18, 288, 304, 562, 566]

private theorem decoded1317 : decodeKey 4 [18, 288, 304, 562, 566] = some code1317 := by
  rw [← serial1317]
  exact decodeKey_serial code1317 (by decide) (by decide +kernel)

private def code1318 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 3, 5].get⟩

private def adj1318 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 9], [2, 8, 13], [4, 7], [6, 8], [5, 7], [4, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1318 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (2, 1), (5, 3), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1318 : Vector Nat 14 := #v[0, 72, 223, 132, 161, 161, 41, 22, 41, 81, 47, 31, 47, 81]

private theorem bfs1318 : bfsCheck 14 (adjData adj1318) (witnessData witness1318) = true := Eq.refl true

private theorem scores1318 : scoresCheck 14 6 (witnessData witness1318) scaled1318.toList = true := Eq.refl true

private theorem margin1318 : marginCheck 14 (adjData adj1318) scaled1318.toList = true := Eq.refl true

private def vertices1318 : Vector code1318.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1318.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1318.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1318.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1318.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1318.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1318.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1318.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1318.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1318.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1318.extra 4))⟩]

private def edges1318 : List (code1318.Vertex × code1318.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1318.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1318.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1318.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1318.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1318.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1318.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1318.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1318.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1318.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1318.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1318.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1318.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1318.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1318.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1318.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1318.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1318.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1318.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1318.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1318.extra 4))⟩, Sum.inl 3)]

private theorem increasing1318 : MostafaCompact.increasing (vertices1318.toList.map (vertexKey code1318)) = true := Eq.refl true

private theorem verticesChecked1318 : (letI := codeOrder code1318; vertexVector code1318.Vertex) = vertices1318 :=
  vertexVector_of_increasing code1318 vertices1318 increasing1318

private theorem edgesChecked1318 : ((orderedEdges code1318) == edges1318) = true := Eq.refl true

private theorem adjRaw1318 : ((predecessorsFrom code1318 vertices1318 edges1318).toList == adj1318.toList) = true := Eq.refl true

private theorem adjChecked1318 : (letI := codeOrder code1318; indexedPredecessors code1318.graph) = adj1318 := by
  rw [← predecessorsFrom_eq, verticesChecked1318, beq_iff_eq.mp edgesChecked1318]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1318)

private theorem serial1318 : serialCode code1318 = [18, 288, 304, 563, 565] := Eq.refl [18, 288, 304, 563, 565]

private theorem decoded1318 : decodeKey 4 [18, 288, 304, 563, 565] = some code1318 := by
  rw [← serial1318]
  exact decodeKey_serial code1318 (by decide) (by decide +kernel)

private def code1319 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 4, 4].get⟩

private def adj1319 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 10], [2, 9, 13], [4, 7], [6, 8], [7, 9], [5, 8], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1319 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1319 : Vector Nat 14 := #v[0, 24, 74, 44, 54, 54, 20, 9, 9, 20, 20, 9, 9, 20]

private theorem bfs1319 : bfsCheck 14 (adjData adj1319) (witnessData witness1319) = true := Eq.refl true

private theorem scores1319 : scoresCheck 14 2 (witnessData witness1319) scaled1319.toList = true := Eq.refl true

private theorem margin1319 : marginCheck 14 (adjData adj1319) scaled1319.toList = true := Eq.refl true

private def vertices1319 : Vector code1319.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1319.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1319.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1319.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1319.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1319.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1319.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1319.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1319.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1319.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1319.extra 4))⟩]

private def edges1319 : List (code1319.Vertex × code1319.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1319.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1319.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1319.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1319.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1319.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1319.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1319.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1319.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1319.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1319.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1319.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1319.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1319.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1319.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1319.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1319.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1319.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1319.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1319.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1319.extra 4))⟩, Sum.inl 3)]

private theorem increasing1319 : MostafaCompact.increasing (vertices1319.toList.map (vertexKey code1319)) = true := Eq.refl true

private theorem verticesChecked1319 : (letI := codeOrder code1319; vertexVector code1319.Vertex) = vertices1319 :=
  vertexVector_of_increasing code1319 vertices1319 increasing1319

private theorem edgesChecked1319 : ((orderedEdges code1319) == edges1319) = true := Eq.refl true

private theorem adjRaw1319 : ((predecessorsFrom code1319 vertices1319 edges1319).toList == adj1319.toList) = true := Eq.refl true

private theorem adjChecked1319 : (letI := codeOrder code1319; indexedPredecessors code1319.graph) = adj1319 := by
  rw [← predecessorsFrom_eq, verticesChecked1319, beq_iff_eq.mp edgesChecked1319]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1319)

private theorem serial1319 : serialCode code1319 = [18, 288, 304, 564, 564] := Eq.refl [18, 288, 304, 564, 564]

private theorem decoded1319 : decodeKey 4 [18, 288, 304, 564, 564] = some code1319 := by
  rw [← serial1319]
  exact decodeKey_serial code1319 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1308).take 12 = [[17, 290, 308, 561, 562], [17, 290, 309, 560, 562], [17, 290, 309, 561, 561], [17, 291, 307, 560, 563], [17, 291, 307, 561, 562], [17, 291, 308, 560, 562], [17, 291, 308, 561, 561], [18, 288, 304, 560, 568], [18, 288, 304, 561, 567], [18, 288, 304, 562, 566], [18, 288, 304, 563, 565], [18, 288, 304, 564, 564]] :=
  Eq.refl [[17, 290, 308, 561, 562], [17, 290, 309, 560, 562], [17, 290, 309, 561, 561], [17, 291, 307, 560, 563], [17, 291, 307, 561, 562], [17, 291, 308, 560, 562], [17, 291, 308, 561, 561], [18, 288, 304, 560, 568], [18, 288, 304, 561, 567], [18, 288, 304, 562, 566], [18, 288, 304, 563, 565], [18, 288, 304, 564, 564]]

theorem slice1308 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1308 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1308 (MostafaFinal.strict_of_compact code1308 adj1308 witness1308
    scaled1308 2 adjChecked1308.symm bfs1308 scores1308 margin1308)
  (scoresOn_cons decoded1309 (MostafaFinal.strict_of_compact code1309 adj1309 witness1309
    scaled1309 6 adjChecked1309.symm bfs1309 scores1309 margin1309)
  (scoresOn_cons decoded1310 (MostafaFinal.strict_of_compact code1310 adj1310 witness1310
    scaled1310 2 adjChecked1310.symm bfs1310 scores1310 margin1310)
  (scoresOn_cons decoded1311 (MostafaFinal.strict_of_compact code1311 adj1311 witness1311
    scaled1311 2 adjChecked1311.symm bfs1311 scores1311 margin1311)
  (scoresOn_cons decoded1312 (MostafaFinal.strict_of_compact code1312 adj1312 witness1312
    scaled1312 2 adjChecked1312.symm bfs1312 scores1312 margin1312)
  (scoresOn_cons decoded1313 (MostafaFinal.strict_of_compact code1313 adj1313 witness1313
    scaled1313 6 adjChecked1313.symm bfs1313 scores1313 margin1313)
  (scoresOn_cons decoded1314 (MostafaFinal.strict_of_compact code1314 adj1314 witness1314
    scaled1314 2 adjChecked1314.symm bfs1314 scores1314 margin1314)
  (scoresOn_cons decoded1315 (MostafaFinal.strict_of_compact code1315 adj1315 witness1315
    scaled1315 2 adjChecked1315.symm bfs1315 scores1315 margin1315)
  (scoresOn_cons decoded1316 (MostafaFinal.strict_of_compact code1316 adj1316 witness1316
    scaled1316 6 adjChecked1316.symm bfs1316 scores1316 margin1316)
  (scoresOn_cons decoded1317 (MostafaFinal.strict_of_compact code1317 adj1317 witness1317
    scaled1317 2 adjChecked1317.symm bfs1317 scores1317 margin1317)
  (scoresOn_cons decoded1318 (MostafaFinal.strict_of_compact code1318 adj1318 witness1318
    scaled1318 6 adjChecked1318.symm bfs1318 scores1318 margin1318)
  (scoresOn_cons decoded1319 (MostafaFinal.strict_of_compact code1319 adj1319 witness1319
    scaled1319 2 adjChecked1319.symm bfs1319 scores1319 margin1319)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1308N12
