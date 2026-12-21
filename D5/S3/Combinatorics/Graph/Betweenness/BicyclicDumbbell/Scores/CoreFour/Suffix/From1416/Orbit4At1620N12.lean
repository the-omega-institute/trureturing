/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1620N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1620 through 1631. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1620N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1620 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 4, 1, 2].get⟩

private def adj1620 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [7, 12, 13], [2, 6], [11, 12, 14], [4, 7], [3, 6], [2, 9], [8, 10], [9, 11], [5, 10], [3, 5], [3, 14], [5, 13]]

private def witness1620 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (5, 1), (0, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1620 : Vector Nat 15 := #v[0, 26, 69, 48, 46, 40, 46, 46, 39, 38, 38, 38, 20, 11, 9]

private theorem bfs1620 : bfsCheck 15 (adjData adj1620) (witnessData witness1620) = true := Eq.refl true

private theorem scores1620 : scoresCheck 15 2 (witnessData witness1620) scaled1620.toList = true := Eq.refl true

private theorem margin1620 : marginCheck 15 (adjData adj1620) scaled1620.toList = true := Eq.refl true

private def vertices1620 : Vector code1620.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1620.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1620.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1620.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1620.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1620.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1620.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1620.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1620.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1620.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1620.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1620.extra 4))⟩]

private def edges1620 : List (code1620.Vertex × code1620.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1620.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1620.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1620.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1620.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1620.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1620.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1620.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1620.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1620.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1620.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1620.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1620.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1620.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1620.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1620.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1620.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1620.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1620.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1620.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1620.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1620.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1620.extra 4))⟩, Sum.inl 3)]

private theorem increasing1620 : MostafaCompact.increasing (vertices1620.toList.map (vertexKey code1620)) = true := Eq.refl true

private theorem verticesChecked1620 : (letI := codeOrder code1620; vertexVector code1620.Vertex) = vertices1620 :=
  vertexVector_of_increasing code1620 vertices1620 increasing1620

private theorem edgesChecked1620 : ((orderedEdges code1620) == edges1620) = true := Eq.refl true

private theorem adjRaw1620 : ((predecessorsFrom code1620 vertices1620 edges1620).toList == adj1620.toList) = true := Eq.refl true

private theorem adjChecked1620 : (letI := codeOrder code1620; indexedPredecessors code1620.graph) = adj1620 := by
  rw [← predecessorsFrom_eq, verticesChecked1620, beq_iff_eq.mp edgesChecked1620]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1620)

private theorem serial1620 : serialCode code1620 = [17, 291, 308, 561, 562] := Eq.refl [17, 291, 308, 561, 562]

private theorem decoded1620 : decodeKey 4 [17, 291, 308, 561, 562] = some code1620 := by
  rw [← serial1620]
  exact decodeKey_serial code1620 (by decide) (by decide +kernel)

private def code1621 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 5, 0, 2].get⟩

private def adj1621 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 13], [2, 6], [3, 12, 14], [4, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [5, 11], [3, 14], [5, 13]]

private def witness1621 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (6, 1), (6, 2), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (4, 2), (3, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1621 : Vector Nat 15 := #v[0, 26, 70, 55, 50, 45, 50, 50, 36, 34, 34, 34, 34, 7, 5]

private theorem bfs1621 : bfsCheck 15 (adjData adj1621) (witnessData witness1621) = true := Eq.refl true

private theorem scores1621 : scoresCheck 15 2 (witnessData witness1621) scaled1621.toList = true := Eq.refl true

private theorem margin1621 : marginCheck 15 (adjData adj1621) scaled1621.toList = true := Eq.refl true

private def vertices1621 : Vector code1621.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1621.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1621.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1621.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1621.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1621.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1621.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1621.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1621.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1621.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1621.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1621.extra 4))⟩]

private def edges1621 : List (code1621.Vertex × code1621.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1621.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1621.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1621.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1621.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1621.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1621.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1621.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1621.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1621.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1621.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1621.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1621.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1621.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1621.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1621.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1621.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1621.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1621.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1621.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1621.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1621.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1621.extra 4))⟩, Sum.inl 3)]

private theorem increasing1621 : MostafaCompact.increasing (vertices1621.toList.map (vertexKey code1621)) = true := Eq.refl true

private theorem verticesChecked1621 : (letI := codeOrder code1621; vertexVector code1621.Vertex) = vertices1621 :=
  vertexVector_of_increasing code1621 vertices1621 increasing1621

private theorem edgesChecked1621 : ((orderedEdges code1621) == edges1621) = true := Eq.refl true

private theorem adjRaw1621 : ((predecessorsFrom code1621 vertices1621 edges1621).toList == adj1621.toList) = true := Eq.refl true

private theorem adjChecked1621 : (letI := codeOrder code1621; indexedPredecessors code1621.graph) = adj1621 := by
  rw [← predecessorsFrom_eq, verticesChecked1621, beq_iff_eq.mp edgesChecked1621]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1621)

private theorem serial1621 : serialCode code1621 = [17, 291, 309, 560, 562] := Eq.refl [17, 291, 309, 560, 562]

private theorem decoded1621 : decodeKey 4 [17, 291, 309, 560, 562] = some code1621 := by
  rw [← serial1621]
  exact decodeKey_serial code1621 (by decide) (by decide +kernel)

private def code1622 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 5, 1, 1].get⟩

private def adj1622 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [7, 12, 14], [2, 6], [12, 13, 14], [4, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 13], [3, 5], [5, 11], [3, 5]]

private def witness1622 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (8, 3), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (7, 3), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (6, 3), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (5, 1), (6, 3), (5, 2), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 3), (4, 1)], #v[(8, 3), (7, 3), (6, 3), (2, 2), (5, 2), (0, 1), (4, 2), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 3), (3, 1), (5, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 3), (5, 2), (2, 1), (4, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (4, 1), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (6, 3), (3, 1), (4, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (5, 1), (6, 3), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (5, 1), (2, 1), (6, 3), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(7, 1), (6, 1), (5, 1), (3, 2), (6, 3), (1, 1), (5, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1622 : Vector Nat 15 := #v[0, 78, 218, 141, 150, 109, 146, 142, 122, 114, 110, 106, 44, 102, 44]

private theorem bfs1622 : bfsCheck 15 (adjData adj1622) (witnessData witness1622) = true := Eq.refl true

private theorem scores1622 : scoresCheck 15 6 (witnessData witness1622) scaled1622.toList = true := Eq.refl true

private theorem margin1622 : marginCheck 15 (adjData adj1622) scaled1622.toList = true := Eq.refl true

private def vertices1622 : Vector code1622.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1622.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1622.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1622.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1622.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1622.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1622.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1622.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1622.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1622.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1622.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1622.extra 4))⟩]

private def edges1622 : List (code1622.Vertex × code1622.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1622.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1622.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1622.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1622.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1622.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1622.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1622.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1622.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1622.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1622.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1622.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1622.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1622.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1622.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1622.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1622.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1622.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1622.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1622.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1622.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1622.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1622.extra 4))⟩, Sum.inl 3)]

private theorem increasing1622 : MostafaCompact.increasing (vertices1622.toList.map (vertexKey code1622)) = true := Eq.refl true

private theorem verticesChecked1622 : (letI := codeOrder code1622; vertexVector code1622.Vertex) = vertices1622 :=
  vertexVector_of_increasing code1622 vertices1622 increasing1622

private theorem edgesChecked1622 : ((orderedEdges code1622) == edges1622) = true := Eq.refl true

private theorem adjRaw1622 : ((predecessorsFrom code1622 vertices1622 edges1622).toList == adj1622.toList) = true := Eq.refl true

private theorem adjChecked1622 : (letI := codeOrder code1622; indexedPredecessors code1622.graph) = adj1622 := by
  rw [← predecessorsFrom_eq, verticesChecked1622, beq_iff_eq.mp edgesChecked1622]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1622)

private theorem serial1622 : serialCode code1622 = [17, 291, 309, 561, 561] := Eq.refl [17, 291, 309, 561, 561]

private theorem decoded1622 : decodeKey 4 [17, 291, 309, 561, 561] = some code1622 := by
  rw [← serial1622]
  exact decodeKey_serial code1622 (by decide) (by decide +kernel)

private def code1623 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 4, 4, 0, 2].get⟩

private def adj1623 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [5, 11, 13], [2, 6], [3, 12, 14], [4, 7], [6, 11], [2, 9], [8, 10], [9, 12], [3, 7], [5, 10], [3, 14], [5, 13]]

private def witness1623 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (3, 1), (7, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (7, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (6, 2)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (5, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (4, 1), (3, 1), (6, 2), (5, 2), (4, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 2), (6, 2), (1, 1), (5, 2), (4, 2), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1623 : Vector Nat 15 := #v[0, 26, 68, 47, 42, 47, 42, 42, 42, 42, 42, 42, 42, 5, 5]

private theorem bfs1623 : bfsCheck 15 (adjData adj1623) (witnessData witness1623) = true := Eq.refl true

private theorem scores1623 : scoresCheck 15 2 (witnessData witness1623) scaled1623.toList = true := Eq.refl true

private theorem margin1623 : marginCheck 15 (adjData adj1623) scaled1623.toList = true := Eq.refl true

private def vertices1623 : Vector code1623.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1623.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1623.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1623.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1623.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1623.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1623.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1623.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1623.extra 1))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1623.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1623.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1623.extra 4))⟩]

private def edges1623 : List (code1623.Vertex × code1623.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1623.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1623.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1623.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1623.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1623.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1623.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1623.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1623.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1623.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1623.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1623.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1623.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1623.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1623.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1623.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1623.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1623.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1623.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1623.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1623.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1623.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1623.extra 4))⟩, Sum.inl 3)]

private theorem increasing1623 : MostafaCompact.increasing (vertices1623.toList.map (vertexKey code1623)) = true := Eq.refl true

private theorem verticesChecked1623 : (letI := codeOrder code1623; vertexVector code1623.Vertex) = vertices1623 :=
  vertexVector_of_increasing code1623 vertices1623 increasing1623

private theorem edgesChecked1623 : ((orderedEdges code1623) == edges1623) = true := Eq.refl true

private theorem adjRaw1623 : ((predecessorsFrom code1623 vertices1623 edges1623).toList == adj1623.toList) = true := Eq.refl true

private theorem adjChecked1623 : (letI := codeOrder code1623; indexedPredecessors code1623.graph) = adj1623 := by
  rw [← predecessorsFrom_eq, verticesChecked1623, beq_iff_eq.mp edgesChecked1623]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1623)

private theorem serial1623 : serialCode code1623 = [17, 292, 308, 560, 562] := Eq.refl [17, 292, 308, 560, 562]

private theorem decoded1623 : decodeKey 4 [17, 292, 308, 560, 562] = some code1623 := by
  rw [← serial1623]
  exact decodeKey_serial code1623 (by decide) (by decide +kernel)

private def code1624 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 4, 4, 1, 1].get⟩

private def adj1624 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [11, 13, 14], [2, 6], [12, 13, 14], [4, 7], [6, 11], [2, 9], [8, 10], [9, 12], [3, 7], [5, 10], [3, 5], [3, 5]]

private def witness1624 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (3, 1), (7, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (8, 2), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (7, 2), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (6, 2), (6, 2)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1), (6, 3), (5, 2), (4, 2), (1, 1), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (6, 3), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 2), (6, 3), (0, 1), (5, 2), (4, 2), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (5, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (6, 3), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 3), (1, 1), (5, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 3), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (6, 3), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (5, 1), (6, 3), (2, 1), (1, 1), (0, 1), (5, 2), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (5, 1), (6, 3), (5, 2), (0, 1), (4, 2), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (5, 1), (1, 1), (6, 3), (5, 2), (3, 1), (2, 1), (1, 1), (4, 2), (0, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1624 : Vector Nat 15 := #v[0, 78, 214, 121, 134, 121, 130, 126, 134, 130, 126, 122, 122, 40, 40]

private theorem bfs1624 : bfsCheck 15 (adjData adj1624) (witnessData witness1624) = true := Eq.refl true

private theorem scores1624 : scoresCheck 15 6 (witnessData witness1624) scaled1624.toList = true := Eq.refl true

private theorem margin1624 : marginCheck 15 (adjData adj1624) scaled1624.toList = true := Eq.refl true

private def vertices1624 : Vector code1624.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1624.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1624.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1624.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1624.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1624.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1624.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1624.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1624.extra 1))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1624.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1624.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1624.extra 4))⟩]

private def edges1624 : List (code1624.Vertex × code1624.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1624.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1624.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1624.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1624.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1624.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1624.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1624.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1624.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1624.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code1624.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1624.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1624.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1624.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1624.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1624.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1624.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1624.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1624.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1624.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1624.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1624.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1624.extra 4))⟩, Sum.inl 3)]

private theorem increasing1624 : MostafaCompact.increasing (vertices1624.toList.map (vertexKey code1624)) = true := Eq.refl true

private theorem verticesChecked1624 : (letI := codeOrder code1624; vertexVector code1624.Vertex) = vertices1624 :=
  vertexVector_of_increasing code1624 vertices1624 increasing1624

private theorem edgesChecked1624 : ((orderedEdges code1624) == edges1624) = true := Eq.refl true

private theorem adjRaw1624 : ((predecessorsFrom code1624 vertices1624 edges1624).toList == adj1624.toList) = true := Eq.refl true

private theorem adjChecked1624 : (letI := codeOrder code1624; indexedPredecessors code1624.graph) = adj1624 := by
  rw [← predecessorsFrom_eq, verticesChecked1624, beq_iff_eq.mp edgesChecked1624]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1624)

private theorem serial1624 : serialCode code1624 = [17, 292, 308, 561, 561] := Eq.refl [17, 292, 308, 561, 561]

private theorem decoded1624 : decodeKey 4 [17, 292, 308, 561, 561] = some code1624 := by
  rw [← serial1624]
  exact decodeKey_serial code1624 (by decide) (by decide +kernel)

private def code1625 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 0, 9].get⟩

private def adj1625 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6], [2, 4, 14], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1625 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1625 : Vector Nat 15 := #v[0, 26, 66, 48, 56, 56, 48, 40, 32, 24, 20, 24, 32, 40, 48]

private theorem bfs1625 : bfsCheck 15 (adjData adj1625) (witnessData witness1625) = true := Eq.refl true

private theorem scores1625 : scoresCheck 15 2 (witnessData witness1625) scaled1625.toList = true := Eq.refl true

private theorem margin1625 : marginCheck 15 (adjData adj1625) scaled1625.toList = true := Eq.refl true

private def vertices1625 : Vector code1625.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1625.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1625.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1625.extra 4))⟩]

private def edges1625 : List (code1625.Vertex × code1625.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1625.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1625.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1625.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1625.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1625.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1625.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1625.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1625.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1625.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1625.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1625.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1625.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1625.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1625.extra 4))⟩, Sum.inl 3)]

private theorem increasing1625 : MostafaCompact.increasing (vertices1625.toList.map (vertexKey code1625)) = true := Eq.refl true

private theorem verticesChecked1625 : (letI := codeOrder code1625; vertexVector code1625.Vertex) = vertices1625 :=
  vertexVector_of_increasing code1625 vertices1625 increasing1625

private theorem edgesChecked1625 : ((orderedEdges code1625) == edges1625) = true := Eq.refl true

private theorem adjRaw1625 : ((predecessorsFrom code1625 vertices1625 edges1625).toList == adj1625.toList) = true := Eq.refl true

private theorem adjChecked1625 : (letI := codeOrder code1625; indexedPredecessors code1625.graph) = adj1625 := by
  rw [← predecessorsFrom_eq, verticesChecked1625, beq_iff_eq.mp edgesChecked1625]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1625)

private theorem serial1625 : serialCode code1625 = [18, 288, 304, 560, 569] := Eq.refl [18, 288, 304, 560, 569]

private theorem decoded1625 : decodeKey 4 [18, 288, 304, 560, 569] = some code1625 := by
  rw [← serial1625]
  exact decodeKey_serial code1625 (by decide) (by decide +kernel)

private def code1626 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 1, 8].get⟩

private def adj1626 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7], [2, 6, 14], [4, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1626 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 2), (3, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (2, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1626 : Vector Nat 15 := #v[0, 26, 76, 48, 56, 56, 10, 44, 36, 28, 20, 20, 28, 36, 44]

private theorem bfs1626 : bfsCheck 15 (adjData adj1626) (witnessData witness1626) = true := Eq.refl true

private theorem scores1626 : scoresCheck 15 2 (witnessData witness1626) scaled1626.toList = true := Eq.refl true

private theorem margin1626 : marginCheck 15 (adjData adj1626) scaled1626.toList = true := Eq.refl true

private def vertices1626 : Vector code1626.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1626.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1626.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1626.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1626.extra 4))⟩]

private def edges1626 : List (code1626.Vertex × code1626.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1626.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1626.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1626.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1626.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1626.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1626.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1626.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1626.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1626.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1626.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1626.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1626.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1626.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1626.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1626.extra 4))⟩, Sum.inl 3)]

private theorem increasing1626 : MostafaCompact.increasing (vertices1626.toList.map (vertexKey code1626)) = true := Eq.refl true

private theorem verticesChecked1626 : (letI := codeOrder code1626; vertexVector code1626.Vertex) = vertices1626 :=
  vertexVector_of_increasing code1626 vertices1626 increasing1626

private theorem edgesChecked1626 : ((orderedEdges code1626) == edges1626) = true := Eq.refl true

private theorem adjRaw1626 : ((predecessorsFrom code1626 vertices1626 edges1626).toList == adj1626.toList) = true := Eq.refl true

private theorem adjChecked1626 : (letI := codeOrder code1626; indexedPredecessors code1626.graph) = adj1626 := by
  rw [← predecessorsFrom_eq, verticesChecked1626, beq_iff_eq.mp edgesChecked1626]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1626)

private theorem serial1626 : serialCode code1626 = [18, 288, 304, 561, 568] := Eq.refl [18, 288, 304, 561, 568]

private theorem decoded1626 : decodeKey 4 [18, 288, 304, 561, 568] = some code1626 := by
  rw [← serial1626]
  exact decodeKey_serial code1626 (by decide) (by decide +kernel)

private def code1627 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 2, 7].get⟩

private def adj1627 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 7, 14], [4, 7], [5, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1627 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (5, 2), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 2), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1627 : Vector Nat 15 := #v[0, 26, 82, 48, 59, 59, 8, 8, 41, 31, 21, 16, 21, 31, 41]

private theorem bfs1627 : bfsCheck 15 (adjData adj1627) (witnessData witness1627) = true := Eq.refl true

private theorem scores1627 : scoresCheck 15 2 (witnessData witness1627) scaled1627.toList = true := Eq.refl true

private theorem margin1627 : marginCheck 15 (adjData adj1627) scaled1627.toList = true := Eq.refl true

private def vertices1627 : Vector code1627.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1627.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1627.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1627.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1627.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1627.extra 4))⟩]

private def edges1627 : List (code1627.Vertex × code1627.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1627.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1627.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1627.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1627.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1627.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1627.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1627.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1627.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1627.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1627.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1627.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1627.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1627.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1627.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1627.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1627.extra 4))⟩, Sum.inl 3)]

private theorem increasing1627 : MostafaCompact.increasing (vertices1627.toList.map (vertexKey code1627)) = true := Eq.refl true

private theorem verticesChecked1627 : (letI := codeOrder code1627; vertexVector code1627.Vertex) = vertices1627 :=
  vertexVector_of_increasing code1627 vertices1627 increasing1627

private theorem edgesChecked1627 : ((orderedEdges code1627) == edges1627) = true := Eq.refl true

private theorem adjRaw1627 : ((predecessorsFrom code1627 vertices1627 edges1627).toList == adj1627.toList) = true := Eq.refl true

private theorem adjChecked1627 : (letI := codeOrder code1627; indexedPredecessors code1627.graph) = adj1627 := by
  rw [← predecessorsFrom_eq, verticesChecked1627, beq_iff_eq.mp edgesChecked1627]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1627)

private theorem serial1627 : serialCode code1627 = [18, 288, 304, 562, 567] := Eq.refl [18, 288, 304, 562, 567]

private theorem decoded1627 : decodeKey 4 [18, 288, 304, 562, 567] = some code1627 := by
  rw [← serial1627]
  exact decodeKey_serial code1627 (by decide) (by decide +kernel)

private def code1628 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 3, 6].get⟩

private def adj1628 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 9], [2, 8, 14], [4, 7], [6, 8], [5, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1628 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1628 : Vector Nat 15 := #v[0, 26, 84, 48, 63, 63, 15, 8, 15, 36, 24, 14, 14, 24, 36]

private theorem bfs1628 : bfsCheck 15 (adjData adj1628) (witnessData witness1628) = true := Eq.refl true

private theorem scores1628 : scoresCheck 15 2 (witnessData witness1628) scaled1628.toList = true := Eq.refl true

private theorem margin1628 : marginCheck 15 (adjData adj1628) scaled1628.toList = true := Eq.refl true

private def vertices1628 : Vector code1628.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1628.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1628.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1628.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1628.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1628.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1628.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1628.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1628.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1628.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1628.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1628.extra 4))⟩]

private def edges1628 : List (code1628.Vertex × code1628.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1628.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1628.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1628.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1628.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1628.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1628.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1628.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1628.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1628.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1628.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1628.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1628.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1628.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1628.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1628.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1628.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1628.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1628.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1628.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1628.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1628.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1628.extra 4))⟩, Sum.inl 3)]

private theorem increasing1628 : MostafaCompact.increasing (vertices1628.toList.map (vertexKey code1628)) = true := Eq.refl true

private theorem verticesChecked1628 : (letI := codeOrder code1628; vertexVector code1628.Vertex) = vertices1628 :=
  vertexVector_of_increasing code1628 vertices1628 increasing1628

private theorem edgesChecked1628 : ((orderedEdges code1628) == edges1628) = true := Eq.refl true

private theorem adjRaw1628 : ((predecessorsFrom code1628 vertices1628 edges1628).toList == adj1628.toList) = true := Eq.refl true

private theorem adjChecked1628 : (letI := codeOrder code1628; indexedPredecessors code1628.graph) = adj1628 := by
  rw [← predecessorsFrom_eq, verticesChecked1628, beq_iff_eq.mp edgesChecked1628]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1628)

private theorem serial1628 : serialCode code1628 = [18, 288, 304, 563, 566] := Eq.refl [18, 288, 304, 563, 566]

private theorem decoded1628 : decodeKey 4 [18, 288, 304, 563, 566] = some code1628 := by
  rw [← serial1628]
  exact decodeKey_serial code1628 (by decide) (by decide +kernel)

private def code1629 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 4, 5].get⟩

private def adj1629 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 10], [2, 9, 14], [4, 7], [6, 8], [7, 9], [5, 8], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1629 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1629 : Vector Nat 15 := #v[0, 26, 85, 48, 65, 65, 22, 10, 10, 22, 30, 17, 11, 17, 30]

private theorem bfs1629 : bfsCheck 15 (adjData adj1629) (witnessData witness1629) = true := Eq.refl true

private theorem scores1629 : scoresCheck 15 2 (witnessData witness1629) scaled1629.toList = true := Eq.refl true

private theorem margin1629 : marginCheck 15 (adjData adj1629) scaled1629.toList = true := Eq.refl true

private def vertices1629 : Vector code1629.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1629.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1629.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1629.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1629.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1629.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1629.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1629.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1629.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1629.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1629.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1629.extra 4))⟩]

private def edges1629 : List (code1629.Vertex × code1629.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1629.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1629.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1629.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1629.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1629.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1629.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1629.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1629.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1629.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1629.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1629.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1629.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1629.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1629.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1629.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1629.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1629.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1629.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1629.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1629.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1629.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1629.extra 4))⟩, Sum.inl 3)]

private theorem increasing1629 : MostafaCompact.increasing (vertices1629.toList.map (vertexKey code1629)) = true := Eq.refl true

private theorem verticesChecked1629 : (letI := codeOrder code1629; vertexVector code1629.Vertex) = vertices1629 :=
  vertexVector_of_increasing code1629 vertices1629 increasing1629

private theorem edgesChecked1629 : ((orderedEdges code1629) == edges1629) = true := Eq.refl true

private theorem adjRaw1629 : ((predecessorsFrom code1629 vertices1629 edges1629).toList == adj1629.toList) = true := Eq.refl true

private theorem adjChecked1629 : (letI := codeOrder code1629; indexedPredecessors code1629.graph) = adj1629 := by
  rw [← predecessorsFrom_eq, verticesChecked1629, beq_iff_eq.mp edgesChecked1629]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1629)

private theorem serial1629 : serialCode code1629 = [18, 288, 304, 564, 565] := Eq.refl [18, 288, 304, 564, 565]

private theorem decoded1629 : decodeKey 4 [18, 288, 304, 564, 565] = some code1629 := by
  rw [← serial1629]
  exact decodeKey_serial code1629 (by decide) (by decide +kernel)

private def code1630 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 0, 8].get⟩

private def adj1630 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 6, 14], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1630 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 3), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (5, 2), (6, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(9, 3), (8, 3), (6, 3), (7, 3), (5, 2), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1630 : Vector Nat 15 := #v[0, 78, 212, 144, 230, 176, 56, 144, 114, 84, 56, 50, 72, 102, 132]

private theorem bfs1630 : bfsCheck 15 (adjData adj1630) (witnessData witness1630) = true := Eq.refl true

private theorem scores1630 : scoresCheck 15 6 (witnessData witness1630) scaled1630.toList = true := Eq.refl true

private theorem margin1630 : marginCheck 15 (adjData adj1630) scaled1630.toList = true := Eq.refl true

private def vertices1630 : Vector code1630.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1630.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1630.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1630.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1630.extra 4))⟩]

private def edges1630 : List (code1630.Vertex × code1630.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1630.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1630.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1630.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1630.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1630.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1630.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1630.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1630.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1630.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1630.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1630.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1630.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1630.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1630.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1630.extra 4))⟩, Sum.inl 3)]

private theorem increasing1630 : MostafaCompact.increasing (vertices1630.toList.map (vertexKey code1630)) = true := Eq.refl true

private theorem verticesChecked1630 : (letI := codeOrder code1630; vertexVector code1630.Vertex) = vertices1630 :=
  vertexVector_of_increasing code1630 vertices1630 increasing1630

private theorem edgesChecked1630 : ((orderedEdges code1630) == edges1630) = true := Eq.refl true

private theorem adjRaw1630 : ((predecessorsFrom code1630 vertices1630 edges1630).toList == adj1630.toList) = true := Eq.refl true

private theorem adjChecked1630 : (letI := codeOrder code1630; indexedPredecessors code1630.graph) = adj1630 := by
  rw [← predecessorsFrom_eq, verticesChecked1630, beq_iff_eq.mp edgesChecked1630]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1630)

private theorem serial1630 : serialCode code1630 = [18, 288, 305, 560, 568] := Eq.refl [18, 288, 305, 560, 568]

private theorem decoded1630 : decodeKey 4 [18, 288, 305, 560, 568] = some code1630 := by
  rw [← serial1630]
  exact decodeKey_serial code1630 (by decide) (by decide +kernel)

private def code1631 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 1, 7].get⟩

private def adj1631 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [6, 7, 14], [2, 5], [4, 5], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1631 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (5, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (4, 1), (5, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1631 : Vector Nat 15 := #v[0, 26, 74, 48, 62, 50, 32, 16, 44, 34, 24, 16, 18, 28, 38]

private theorem bfs1631 : bfsCheck 15 (adjData adj1631) (witnessData witness1631) = true := Eq.refl true

private theorem scores1631 : scoresCheck 15 2 (witnessData witness1631) scaled1631.toList = true := Eq.refl true

private theorem margin1631 : marginCheck 15 (adjData adj1631) scaled1631.toList = true := Eq.refl true

private def vertices1631 : Vector code1631.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1631.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1631.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1631.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1631.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1631.extra 4))⟩]

private def edges1631 : List (code1631.Vertex × code1631.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1631.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1631.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1631.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1631.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1631.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1631.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1631.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1631.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1631.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1631.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1631.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1631.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1631.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1631.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1631.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1631.extra 4))⟩, Sum.inl 3)]

private theorem increasing1631 : MostafaCompact.increasing (vertices1631.toList.map (vertexKey code1631)) = true := Eq.refl true

private theorem verticesChecked1631 : (letI := codeOrder code1631; vertexVector code1631.Vertex) = vertices1631 :=
  vertexVector_of_increasing code1631 vertices1631 increasing1631

private theorem edgesChecked1631 : ((orderedEdges code1631) == edges1631) = true := Eq.refl true

private theorem adjRaw1631 : ((predecessorsFrom code1631 vertices1631 edges1631).toList == adj1631.toList) = true := Eq.refl true

private theorem adjChecked1631 : (letI := codeOrder code1631; indexedPredecessors code1631.graph) = adj1631 := by
  rw [← predecessorsFrom_eq, verticesChecked1631, beq_iff_eq.mp edgesChecked1631]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1631)

private theorem serial1631 : serialCode code1631 = [18, 288, 305, 561, 567] := Eq.refl [18, 288, 305, 561, 567]

private theorem decoded1631 : decodeKey 4 [18, 288, 305, 561, 567] = some code1631 := by
  rw [← serial1631]
  exact decodeKey_serial code1631 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1620).take 12 = [[17, 291, 308, 561, 562], [17, 291, 309, 560, 562], [17, 291, 309, 561, 561], [17, 292, 308, 560, 562], [17, 292, 308, 561, 561], [18, 288, 304, 560, 569], [18, 288, 304, 561, 568], [18, 288, 304, 562, 567], [18, 288, 304, 563, 566], [18, 288, 304, 564, 565], [18, 288, 305, 560, 568], [18, 288, 305, 561, 567]] :=
  Eq.refl [[17, 291, 308, 561, 562], [17, 291, 309, 560, 562], [17, 291, 309, 561, 561], [17, 292, 308, 560, 562], [17, 292, 308, 561, 561], [18, 288, 304, 560, 569], [18, 288, 304, 561, 568], [18, 288, 304, 562, 567], [18, 288, 304, 563, 566], [18, 288, 304, 564, 565], [18, 288, 305, 560, 568], [18, 288, 305, 561, 567]]

theorem slice1620 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1620 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1620 (MostafaFinal.strict_of_compact code1620 adj1620 witness1620
    scaled1620 2 adjChecked1620.symm bfs1620 scores1620 margin1620)
  (scoresOn_cons decoded1621 (MostafaFinal.strict_of_compact code1621 adj1621 witness1621
    scaled1621 2 adjChecked1621.symm bfs1621 scores1621 margin1621)
  (scoresOn_cons decoded1622 (MostafaFinal.strict_of_compact code1622 adj1622 witness1622
    scaled1622 6 adjChecked1622.symm bfs1622 scores1622 margin1622)
  (scoresOn_cons decoded1623 (MostafaFinal.strict_of_compact code1623 adj1623 witness1623
    scaled1623 2 adjChecked1623.symm bfs1623 scores1623 margin1623)
  (scoresOn_cons decoded1624 (MostafaFinal.strict_of_compact code1624 adj1624 witness1624
    scaled1624 6 adjChecked1624.symm bfs1624 scores1624 margin1624)
  (scoresOn_cons decoded1625 (MostafaFinal.strict_of_compact code1625 adj1625 witness1625
    scaled1625 2 adjChecked1625.symm bfs1625 scores1625 margin1625)
  (scoresOn_cons decoded1626 (MostafaFinal.strict_of_compact code1626 adj1626 witness1626
    scaled1626 2 adjChecked1626.symm bfs1626 scores1626 margin1626)
  (scoresOn_cons decoded1627 (MostafaFinal.strict_of_compact code1627 adj1627 witness1627
    scaled1627 2 adjChecked1627.symm bfs1627 scores1627 margin1627)
  (scoresOn_cons decoded1628 (MostafaFinal.strict_of_compact code1628 adj1628 witness1628
    scaled1628 2 adjChecked1628.symm bfs1628 scores1628 margin1628)
  (scoresOn_cons decoded1629 (MostafaFinal.strict_of_compact code1629 adj1629 witness1629
    scaled1629 2 adjChecked1629.symm bfs1629 scores1629 margin1629)
  (scoresOn_cons decoded1630 (MostafaFinal.strict_of_compact code1630 adj1630 witness1630
    scaled1630 6 adjChecked1630.symm bfs1630 scores1630 margin1630)
  (scoresOn_cons decoded1631 (MostafaFinal.strict_of_compact code1631 adj1631 witness1631
    scaled1631 2 adjChecked1631.symm bfs1631 scores1631 margin1631)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1620N12
