/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1044N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1044 through 1055. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1044N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1044 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 4, 1, 1].get⟩

private def adj1044 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 7], [6, 11, 12], [1, 5], [10, 11, 12], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [4, 9], [2, 4], [2, 4]]

private def witness1044 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (5, 1), (5, 2), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 2), (5, 2), (0, 1), (4, 2), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 2), (4, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 2), (5, 1), (1, 1), (5, 2), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1044 : Vector Nat 13 := #v[0, 42, 33, 32, 29, 32, 32, 28, 28, 28, 28, 10, 10]

private theorem bfs1044 : bfsCheck 13 (adjData adj1044) (witnessData witness1044) = true := Eq.refl true

private theorem scores1044 : scoresCheck 13 2 (witnessData witness1044) scaled1044.toList = true := Eq.refl true

private theorem margin1044 : marginCheck 13 (adjData adj1044) scaled1044.toList = true := Eq.refl true

private def vertices1044 : Vector code1044.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1044.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1044.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1044.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1044.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1044.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1044.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1044.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1044.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1044.extra 4))⟩]

private def edges1044 : List (code1044.Vertex × code1044.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1044.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1044.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1044.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1044.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1044.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1044.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1044.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1044.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1044.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1044.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1044.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1044.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1044.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1044.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1044.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1044.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1044.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1044.extra 4))⟩, Sum.inl 3)]

private theorem increasing1044 : MostafaCompact.increasing (vertices1044.toList.map (vertexKey code1044)) = true := Eq.refl true

private theorem verticesChecked1044 : (letI := codeOrder code1044; vertexVector code1044.Vertex) = vertices1044 :=
  vertexVector_of_increasing code1044 vertices1044 increasing1044

private theorem edgesChecked1044 : ((orderedEdges code1044) == edges1044) = true := Eq.refl true

private theorem adjRaw1044 : ((predecessorsFrom code1044 vertices1044 edges1044).toList == adj1044.toList) = true := Eq.refl true

private theorem adjChecked1044 : (letI := codeOrder code1044; indexedPredecessors code1044.graph) = adj1044 := by
  rw [← predecessorsFrom_eq, verticesChecked1044, beq_iff_eq.mp edgesChecked1044]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1044)

private theorem serial1044 : serialCode code1044 = [16, 291, 308, 561, 561] := Eq.refl [16, 291, 308, 561, 561]

private theorem decoded1044 : decodeKey 4 [16, 291, 308, 561, 561] = some code1044 := by
  rw [← serial1044]
  exact decodeKey_serial code1044 (by decide) (by decide +kernel)

private def code1045 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 0, 8].get⟩

private def adj1045 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5], [2, 3, 12], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1045 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1045 : Vector Nat 13 := #v[0, 22, 40, 40, 40, 34, 28, 22, 16, 16, 22, 28, 34]

private theorem bfs1045 : bfsCheck 13 (adjData adj1045) (witnessData witness1045) = true := Eq.refl true

private theorem scores1045 : scoresCheck 13 2 (witnessData witness1045) scaled1045.toList = true := Eq.refl true

private theorem margin1045 : marginCheck 13 (adjData adj1045) scaled1045.toList = true := Eq.refl true

private def vertices1045 : Vector code1045.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1045.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1045.extra 4))⟩]

private def edges1045 : List (code1045.Vertex × code1045.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1045.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1045.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1045.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1045.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1045.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1045.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1045.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1045.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1045.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1045.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1045.extra 4))⟩, Sum.inl 3)]

private theorem increasing1045 : MostafaCompact.increasing (vertices1045.toList.map (vertexKey code1045)) = true := Eq.refl true

private theorem verticesChecked1045 : (letI := codeOrder code1045; vertexVector code1045.Vertex) = vertices1045 :=
  vertexVector_of_increasing code1045 vertices1045 increasing1045

private theorem edgesChecked1045 : ((orderedEdges code1045) == edges1045) = true := Eq.refl true

private theorem adjRaw1045 : ((predecessorsFrom code1045 vertices1045 edges1045).toList == adj1045.toList) = true := Eq.refl true

private theorem adjChecked1045 : (letI := codeOrder code1045; indexedPredecessors code1045.graph) = adj1045 := by
  rw [← predecessorsFrom_eq, verticesChecked1045, beq_iff_eq.mp edgesChecked1045]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1045)

private theorem serial1045 : serialCode code1045 = [17, 288, 304, 560, 568] := Eq.refl [17, 288, 304, 560, 568]

private theorem decoded1045 : decodeKey 4 [17, 288, 304, 560, 568] = some code1045 := by
  rw [← serial1045]
  exact decodeKey_serial code1045 (by decide) (by decide +kernel)

private def code1046 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 1, 7].get⟩

private def adj1046 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6], [2, 5, 12], [3, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1046 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 3), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (4, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 3), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1046 : Vector Nat 13 := #v[0, 66, 146, 123, 123, 26, 94, 74, 54, 44, 54, 74, 94]

private theorem bfs1046 : bfsCheck 13 (adjData adj1046) (witnessData witness1046) = true := Eq.refl true

private theorem scores1046 : scoresCheck 13 6 (witnessData witness1046) scaled1046.toList = true := Eq.refl true

private theorem margin1046 : marginCheck 13 (adjData adj1046) scaled1046.toList = true := Eq.refl true

private def vertices1046 : Vector code1046.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1046.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1046.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1046.extra 4))⟩]

private def edges1046 : List (code1046.Vertex × code1046.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1046.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1046.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1046.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1046.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1046.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1046.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1046.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1046.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1046.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1046.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1046.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1046.extra 4))⟩, Sum.inl 3)]

private theorem increasing1046 : MostafaCompact.increasing (vertices1046.toList.map (vertexKey code1046)) = true := Eq.refl true

private theorem verticesChecked1046 : (letI := codeOrder code1046; vertexVector code1046.Vertex) = vertices1046 :=
  vertexVector_of_increasing code1046 vertices1046 increasing1046

private theorem edgesChecked1046 : ((orderedEdges code1046) == edges1046) = true := Eq.refl true

private theorem adjRaw1046 : ((predecessorsFrom code1046 vertices1046 edges1046).toList == adj1046.toList) = true := Eq.refl true

private theorem adjChecked1046 : (letI := codeOrder code1046; indexedPredecessors code1046.graph) = adj1046 := by
  rw [← predecessorsFrom_eq, verticesChecked1046, beq_iff_eq.mp edgesChecked1046]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1046)

private theorem serial1046 : serialCode code1046 = [17, 288, 304, 561, 567] := Eq.refl [17, 288, 304, 561, 567]

private theorem decoded1046 : decodeKey 4 [17, 288, 304, 561, 567] = some code1046 := by
  rw [← serial1046]
  exact decodeKey_serial code1046 (by decide) (by decide +kernel)

private def code1047 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 2, 6].get⟩

private def adj1047 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 6, 12], [3, 6], [4, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1047 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1047 : Vector Nat 13 := #v[0, 22, 52, 42, 42, 7, 7, 28, 20, 13, 13, 20, 28]

private theorem bfs1047 : bfsCheck 13 (adjData adj1047) (witnessData witness1047) = true := Eq.refl true

private theorem scores1047 : scoresCheck 13 2 (witnessData witness1047) scaled1047.toList = true := Eq.refl true

private theorem margin1047 : marginCheck 13 (adjData adj1047) scaled1047.toList = true := Eq.refl true

private def vertices1047 : Vector code1047.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1047.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1047.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1047.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1047.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1047.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1047.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1047.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1047.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1047.extra 4))⟩]

private def edges1047 : List (code1047.Vertex × code1047.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1047.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1047.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1047.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1047.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1047.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1047.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1047.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1047.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1047.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1047.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1047.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1047.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1047.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1047.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1047.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1047.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1047.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1047.extra 4))⟩, Sum.inl 3)]

private theorem increasing1047 : MostafaCompact.increasing (vertices1047.toList.map (vertexKey code1047)) = true := Eq.refl true

private theorem verticesChecked1047 : (letI := codeOrder code1047; vertexVector code1047.Vertex) = vertices1047 :=
  vertexVector_of_increasing code1047 vertices1047 increasing1047

private theorem edgesChecked1047 : ((orderedEdges code1047) == edges1047) = true := Eq.refl true

private theorem adjRaw1047 : ((predecessorsFrom code1047 vertices1047 edges1047).toList == adj1047.toList) = true := Eq.refl true

private theorem adjChecked1047 : (letI := codeOrder code1047; indexedPredecessors code1047.graph) = adj1047 := by
  rw [← predecessorsFrom_eq, verticesChecked1047, beq_iff_eq.mp edgesChecked1047]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1047)

private theorem serial1047 : serialCode code1047 = [17, 288, 304, 562, 566] := Eq.refl [17, 288, 304, 562, 566]

private theorem decoded1047 : decodeKey 4 [17, 288, 304, 562, 566] = some code1047 := by
  rw [← serial1047]
  exact decodeKey_serial code1047 (by decide) (by decide +kernel)

private def code1048 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 3, 5].get⟩

private def adj1048 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 7, 12], [3, 6], [5, 7], [4, 6], [3, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1048 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (5, 3), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1048 : Vector Nat 13 := #v[0, 66, 163, 137, 137, 38, 22, 38, 72, 44, 31, 44, 72]

private theorem bfs1048 : bfsCheck 13 (adjData adj1048) (witnessData witness1048) = true := Eq.refl true

private theorem scores1048 : scoresCheck 13 6 (witnessData witness1048) scaled1048.toList = true := Eq.refl true

private theorem margin1048 : marginCheck 13 (adjData adj1048) scaled1048.toList = true := Eq.refl true

private def vertices1048 : Vector code1048.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1048.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1048.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1048.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1048.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1048.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1048.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1048.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1048.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1048.extra 4))⟩]

private def edges1048 : List (code1048.Vertex × code1048.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1048.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1048.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1048.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1048.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1048.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1048.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1048.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1048.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1048.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1048.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1048.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1048.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1048.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1048.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1048.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1048.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1048.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1048.extra 4))⟩, Sum.inl 3)]

private theorem increasing1048 : MostafaCompact.increasing (vertices1048.toList.map (vertexKey code1048)) = true := Eq.refl true

private theorem verticesChecked1048 : (letI := codeOrder code1048; vertexVector code1048.Vertex) = vertices1048 :=
  vertexVector_of_increasing code1048 vertices1048 increasing1048

private theorem edgesChecked1048 : ((orderedEdges code1048) == edges1048) = true := Eq.refl true

private theorem adjRaw1048 : ((predecessorsFrom code1048 vertices1048 edges1048).toList == adj1048.toList) = true := Eq.refl true

private theorem adjChecked1048 : (letI := codeOrder code1048; indexedPredecessors code1048.graph) = adj1048 := by
  rw [← predecessorsFrom_eq, verticesChecked1048, beq_iff_eq.mp edgesChecked1048]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1048)

private theorem serial1048 : serialCode code1048 = [17, 288, 304, 563, 565] := Eq.refl [17, 288, 304, 563, 565]

private theorem decoded1048 : decodeKey 4 [17, 288, 304, 563, 565] = some code1048 := by
  rw [← serial1048]
  exact decodeKey_serial code1048 (by decide) (by decide +kernel)

private def code1049 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 4, 4].get⟩

private def adj1049 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 9], [2, 8, 12], [3, 6], [5, 7], [6, 8], [4, 7], [3, 10], [9, 11], [10, 12], [4, 11]]

private def witness1049 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1049 : Vector Nat 13 := #v[0, 22, 54, 46, 46, 18, 9, 9, 18, 18, 9, 9, 18]

private theorem bfs1049 : bfsCheck 13 (adjData adj1049) (witnessData witness1049) = true := Eq.refl true

private theorem scores1049 : scoresCheck 13 2 (witnessData witness1049) scaled1049.toList = true := Eq.refl true

private theorem margin1049 : marginCheck 13 (adjData adj1049) scaled1049.toList = true := Eq.refl true

private def vertices1049 : Vector code1049.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1049.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1049.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1049.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1049.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1049.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1049.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1049.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1049.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1049.extra 4))⟩]

private def edges1049 : List (code1049.Vertex × code1049.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1049.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1049.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1049.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1049.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1049.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1049.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1049.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1049.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1049.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1049.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1049.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1049.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1049.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1049.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1049.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1049.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1049.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1049.extra 4))⟩, Sum.inl 3)]

private theorem increasing1049 : MostafaCompact.increasing (vertices1049.toList.map (vertexKey code1049)) = true := Eq.refl true

private theorem verticesChecked1049 : (letI := codeOrder code1049; vertexVector code1049.Vertex) = vertices1049 :=
  vertexVector_of_increasing code1049 vertices1049 increasing1049

private theorem edgesChecked1049 : ((orderedEdges code1049) == edges1049) = true := Eq.refl true

private theorem adjRaw1049 : ((predecessorsFrom code1049 vertices1049 edges1049).toList == adj1049.toList) = true := Eq.refl true

private theorem adjChecked1049 : (letI := codeOrder code1049; indexedPredecessors code1049.graph) = adj1049 := by
  rw [← predecessorsFrom_eq, verticesChecked1049, beq_iff_eq.mp edgesChecked1049]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1049)

private theorem serial1049 : serialCode code1049 = [17, 288, 304, 564, 564] := Eq.refl [17, 288, 304, 564, 564]

private theorem decoded1049 : decodeKey 4 [17, 288, 304, 564, 564] = some code1049 := by
  rw [← serial1049]
  exact decodeKey_serial code1049 (by decide) (by decide +kernel)

private def code1050 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 0, 7].get⟩

private def adj1050 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 5, 12], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1050 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1050 : Vector Nat 13 := #v[0, 22, 44, 54, 42, 12, 34, 26, 18, 12, 14, 22, 30]

private theorem bfs1050 : bfsCheck 13 (adjData adj1050) (witnessData witness1050) = true := Eq.refl true

private theorem scores1050 : scoresCheck 13 2 (witnessData witness1050) scaled1050.toList = true := Eq.refl true

private theorem margin1050 : marginCheck 13 (adjData adj1050) scaled1050.toList = true := Eq.refl true

private def vertices1050 : Vector code1050.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1050.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1050.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1050.extra 4))⟩]

private def edges1050 : List (code1050.Vertex × code1050.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1050.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1050.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1050.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1050.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1050.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1050.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1050.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1050.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1050.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1050.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1050.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1050.extra 4))⟩, Sum.inl 3)]

private theorem increasing1050 : MostafaCompact.increasing (vertices1050.toList.map (vertexKey code1050)) = true := Eq.refl true

private theorem verticesChecked1050 : (letI := codeOrder code1050; vertexVector code1050.Vertex) = vertices1050 :=
  vertexVector_of_increasing code1050 vertices1050 increasing1050

private theorem edgesChecked1050 : ((orderedEdges code1050) == edges1050) = true := Eq.refl true

private theorem adjRaw1050 : ((predecessorsFrom code1050 vertices1050 edges1050).toList == adj1050.toList) = true := Eq.refl true

private theorem adjChecked1050 : (letI := codeOrder code1050; indexedPredecessors code1050.graph) = adj1050 := by
  rw [← predecessorsFrom_eq, verticesChecked1050, beq_iff_eq.mp edgesChecked1050]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1050)

private theorem serial1050 : serialCode code1050 = [17, 288, 305, 560, 567] := Eq.refl [17, 288, 305, 560, 567]

private theorem decoded1050 : decodeKey 4 [17, 288, 305, 560, 567] = some code1050 := by
  rw [← serial1050]
  exact decodeKey_serial code1050 (by decide) (by decide +kernel)

private def code1051 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 1, 6].get⟩

private def adj1051 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [5, 6, 12], [2, 4], [3, 4], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1051 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1051 : Vector Nat 13 := #v[0, 22, 47, 44, 36, 21, 12, 30, 22, 15, 13, 18, 26]

private theorem bfs1051 : bfsCheck 13 (adjData adj1051) (witnessData witness1051) = true := Eq.refl true

private theorem scores1051 : scoresCheck 13 2 (witnessData witness1051) scaled1051.toList = true := Eq.refl true

private theorem margin1051 : marginCheck 13 (adjData adj1051) scaled1051.toList = true := Eq.refl true

private def vertices1051 : Vector code1051.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1051.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1051.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1051.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1051.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1051.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1051.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1051.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1051.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1051.extra 4))⟩]

private def edges1051 : List (code1051.Vertex × code1051.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1051.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1051.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1051.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1051.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1051.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1051.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1051.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1051.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1051.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1051.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1051.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1051.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1051.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1051.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1051.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1051.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1051.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1051.extra 4))⟩, Sum.inl 3)]

private theorem increasing1051 : MostafaCompact.increasing (vertices1051.toList.map (vertexKey code1051)) = true := Eq.refl true

private theorem verticesChecked1051 : (letI := codeOrder code1051; vertexVector code1051.Vertex) = vertices1051 :=
  vertexVector_of_increasing code1051 vertices1051 increasing1051

private theorem edgesChecked1051 : ((orderedEdges code1051) == edges1051) = true := Eq.refl true

private theorem adjRaw1051 : ((predecessorsFrom code1051 vertices1051 edges1051).toList == adj1051.toList) = true := Eq.refl true

private theorem adjChecked1051 : (letI := codeOrder code1051; indexedPredecessors code1051.graph) = adj1051 := by
  rw [← predecessorsFrom_eq, verticesChecked1051, beq_iff_eq.mp edgesChecked1051]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1051)

private theorem serial1051 : serialCode code1051 = [17, 288, 305, 561, 566] := Eq.refl [17, 288, 305, 561, 566]

private theorem decoded1051 : decodeKey 4 [17, 288, 305, 561, 566] = some code1051 := by
  rw [← serial1051]
  exact decodeKey_serial code1051 (by decide) (by decide +kernel)

private def code1052 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 2, 5].get⟩

private def adj1052 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 7, 12], [2, 4], [3, 7], [4, 6], [3, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1052 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1052 : Vector Nat 13 := #v[0, 22, 50, 44, 36, 24, 12, 10, 26, 18, 12, 14, 22]

private theorem bfs1052 : bfsCheck 13 (adjData adj1052) (witnessData witness1052) = true := Eq.refl true

private theorem scores1052 : scoresCheck 13 2 (witnessData witness1052) scaled1052.toList = true := Eq.refl true

private theorem margin1052 : marginCheck 13 (adjData adj1052) scaled1052.toList = true := Eq.refl true

private def vertices1052 : Vector code1052.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1052.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1052.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1052.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1052.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1052.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1052.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1052.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1052.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1052.extra 4))⟩]

private def edges1052 : List (code1052.Vertex × code1052.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1052.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1052.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1052.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1052.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1052.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1052.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1052.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1052.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1052.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1052.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1052.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1052.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1052.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1052.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1052.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1052.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1052.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1052.extra 4))⟩, Sum.inl 3)]

private theorem increasing1052 : MostafaCompact.increasing (vertices1052.toList.map (vertexKey code1052)) = true := Eq.refl true

private theorem verticesChecked1052 : (letI := codeOrder code1052; vertexVector code1052.Vertex) = vertices1052 :=
  vertexVector_of_increasing code1052 vertices1052 increasing1052

private theorem edgesChecked1052 : ((orderedEdges code1052) == edges1052) = true := Eq.refl true

private theorem adjRaw1052 : ((predecessorsFrom code1052 vertices1052 edges1052).toList == adj1052.toList) = true := Eq.refl true

private theorem adjChecked1052 : (letI := codeOrder code1052; indexedPredecessors code1052.graph) = adj1052 := by
  rw [← predecessorsFrom_eq, verticesChecked1052, beq_iff_eq.mp edgesChecked1052]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1052)

private theorem serial1052 : serialCode code1052 = [17, 288, 305, 562, 565] := Eq.refl [17, 288, 305, 562, 565]

private theorem decoded1052 : decodeKey 4 [17, 288, 305, 562, 565] = some code1052 := by
  rw [← serial1052]
  exact decodeKey_serial code1052 (by decide) (by decide +kernel)

private def code1053 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 3, 4].get⟩

private def adj1053 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 9], [5, 8, 12], [2, 4], [3, 7], [6, 8], [4, 7], [3, 10], [9, 11], [10, 12], [4, 11]]

private def witness1053 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1053 : Vector Nat 13 := #v[0, 22, 51, 45, 37, 25, 16, 10, 12, 21, 13, 11, 17]

private theorem bfs1053 : bfsCheck 13 (adjData adj1053) (witnessData witness1053) = true := Eq.refl true

private theorem scores1053 : scoresCheck 13 2 (witnessData witness1053) scaled1053.toList = true := Eq.refl true

private theorem margin1053 : marginCheck 13 (adjData adj1053) scaled1053.toList = true := Eq.refl true

private def vertices1053 : Vector code1053.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1053.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1053.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1053.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1053.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1053.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1053.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1053.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1053.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1053.extra 4))⟩]

private def edges1053 : List (code1053.Vertex × code1053.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1053.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1053.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1053.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1053.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1053.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1053.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1053.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1053.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1053.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1053.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1053.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1053.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1053.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1053.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1053.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1053.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1053.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1053.extra 4))⟩, Sum.inl 3)]

private theorem increasing1053 : MostafaCompact.increasing (vertices1053.toList.map (vertexKey code1053)) = true := Eq.refl true

private theorem verticesChecked1053 : (letI := codeOrder code1053; vertexVector code1053.Vertex) = vertices1053 :=
  vertexVector_of_increasing code1053 vertices1053 increasing1053

private theorem edgesChecked1053 : ((orderedEdges code1053) == edges1053) = true := Eq.refl true

private theorem adjRaw1053 : ((predecessorsFrom code1053 vertices1053 edges1053).toList == adj1053.toList) = true := Eq.refl true

private theorem adjChecked1053 : (letI := codeOrder code1053; indexedPredecessors code1053.graph) = adj1053 := by
  rw [← predecessorsFrom_eq, verticesChecked1053, beq_iff_eq.mp edgesChecked1053]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1053)

private theorem serial1053 : serialCode code1053 = [17, 288, 305, 563, 564] := Eq.refl [17, 288, 305, 563, 564]

private theorem decoded1053 : decodeKey 4 [17, 288, 305, 563, 564] = some code1053 := by
  rw [← serial1053]
  exact decodeKey_serial code1053 (by decide) (by decide +kernel)

private def code1054 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 0, 6].get⟩

private def adj1054 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 6, 12], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1054 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 2), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1054 : Vector Nat 13 := #v[0, 22, 48, 62, 44, 6, 8, 31, 21, 12, 10, 17, 27]

private theorem bfs1054 : bfsCheck 13 (adjData adj1054) (witnessData witness1054) = true := Eq.refl true

private theorem scores1054 : scoresCheck 13 2 (witnessData witness1054) scaled1054.toList = true := Eq.refl true

private theorem margin1054 : marginCheck 13 (adjData adj1054) scaled1054.toList = true := Eq.refl true

private def vertices1054 : Vector code1054.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1054.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1054.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1054.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1054.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1054.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1054.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1054.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1054.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1054.extra 4))⟩]

private def edges1054 : List (code1054.Vertex × code1054.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1054.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1054.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1054.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1054.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1054.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1054.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1054.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1054.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1054.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1054.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1054.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1054.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1054.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1054.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1054.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1054.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1054.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1054.extra 4))⟩, Sum.inl 3)]

private theorem increasing1054 : MostafaCompact.increasing (vertices1054.toList.map (vertexKey code1054)) = true := Eq.refl true

private theorem verticesChecked1054 : (letI := codeOrder code1054; vertexVector code1054.Vertex) = vertices1054 :=
  vertexVector_of_increasing code1054 vertices1054 increasing1054

private theorem edgesChecked1054 : ((orderedEdges code1054) == edges1054) = true := Eq.refl true

private theorem adjRaw1054 : ((predecessorsFrom code1054 vertices1054 edges1054).toList == adj1054.toList) = true := Eq.refl true

private theorem adjChecked1054 : (letI := codeOrder code1054; indexedPredecessors code1054.graph) = adj1054 := by
  rw [← predecessorsFrom_eq, verticesChecked1054, beq_iff_eq.mp edgesChecked1054]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1054)

private theorem serial1054 : serialCode code1054 = [17, 288, 306, 560, 566] := Eq.refl [17, 288, 306, 560, 566]

private theorem decoded1054 : decodeKey 4 [17, 288, 306, 560, 566] = some code1054 := by
  rw [← serial1054]
  exact decodeKey_serial code1054 (by decide) (by decide +kernel)

private def code1055 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 1, 5].get⟩

private def adj1055 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [6, 7, 12], [2, 6], [4, 5], [3, 4], [3, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1055 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 3), (6, 3), (5, 3), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1055 : Vector Nat 13 := #v[0, 66, 152, 157, 109, 50, 48, 59, 82, 54, 35, 38, 62]

private theorem bfs1055 : bfsCheck 13 (adjData adj1055) (witnessData witness1055) = true := Eq.refl true

private theorem scores1055 : scoresCheck 13 6 (witnessData witness1055) scaled1055.toList = true := Eq.refl true

private theorem margin1055 : marginCheck 13 (adjData adj1055) scaled1055.toList = true := Eq.refl true

private def vertices1055 : Vector code1055.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1055.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1055.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1055.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1055.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1055.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1055.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1055.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1055.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1055.extra 4))⟩]

private def edges1055 : List (code1055.Vertex × code1055.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1055.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1055.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1055.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1055.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1055.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1055.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1055.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1055.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1055.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1055.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1055.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1055.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1055.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1055.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1055.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1055.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1055.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1055.extra 4))⟩, Sum.inl 3)]

private theorem increasing1055 : MostafaCompact.increasing (vertices1055.toList.map (vertexKey code1055)) = true := Eq.refl true

private theorem verticesChecked1055 : (letI := codeOrder code1055; vertexVector code1055.Vertex) = vertices1055 :=
  vertexVector_of_increasing code1055 vertices1055 increasing1055

private theorem edgesChecked1055 : ((orderedEdges code1055) == edges1055) = true := Eq.refl true

private theorem adjRaw1055 : ((predecessorsFrom code1055 vertices1055 edges1055).toList == adj1055.toList) = true := Eq.refl true

private theorem adjChecked1055 : (letI := codeOrder code1055; indexedPredecessors code1055.graph) = adj1055 := by
  rw [← predecessorsFrom_eq, verticesChecked1055, beq_iff_eq.mp edgesChecked1055]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1055)

private theorem serial1055 : serialCode code1055 = [17, 288, 306, 561, 565] := Eq.refl [17, 288, 306, 561, 565]

private theorem decoded1055 : decodeKey 4 [17, 288, 306, 561, 565] = some code1055 := by
  rw [← serial1055]
  exact decodeKey_serial code1055 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1044).take 12 = [[16, 291, 308, 561, 561], [17, 288, 304, 560, 568], [17, 288, 304, 561, 567], [17, 288, 304, 562, 566], [17, 288, 304, 563, 565], [17, 288, 304, 564, 564], [17, 288, 305, 560, 567], [17, 288, 305, 561, 566], [17, 288, 305, 562, 565], [17, 288, 305, 563, 564], [17, 288, 306, 560, 566], [17, 288, 306, 561, 565]] :=
  Eq.refl [[16, 291, 308, 561, 561], [17, 288, 304, 560, 568], [17, 288, 304, 561, 567], [17, 288, 304, 562, 566], [17, 288, 304, 563, 565], [17, 288, 304, 564, 564], [17, 288, 305, 560, 567], [17, 288, 305, 561, 566], [17, 288, 305, 562, 565], [17, 288, 305, 563, 564], [17, 288, 306, 560, 566], [17, 288, 306, 561, 565]]

theorem slice1044 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1044 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1044 (MostafaFinal.strict_of_compact code1044 adj1044 witness1044
    scaled1044 2 adjChecked1044.symm bfs1044 scores1044 margin1044)
  (scoresOn_cons decoded1045 (MostafaFinal.strict_of_compact code1045 adj1045 witness1045
    scaled1045 2 adjChecked1045.symm bfs1045 scores1045 margin1045)
  (scoresOn_cons decoded1046 (MostafaFinal.strict_of_compact code1046 adj1046 witness1046
    scaled1046 6 adjChecked1046.symm bfs1046 scores1046 margin1046)
  (scoresOn_cons decoded1047 (MostafaFinal.strict_of_compact code1047 adj1047 witness1047
    scaled1047 2 adjChecked1047.symm bfs1047 scores1047 margin1047)
  (scoresOn_cons decoded1048 (MostafaFinal.strict_of_compact code1048 adj1048 witness1048
    scaled1048 6 adjChecked1048.symm bfs1048 scores1048 margin1048)
  (scoresOn_cons decoded1049 (MostafaFinal.strict_of_compact code1049 adj1049 witness1049
    scaled1049 2 adjChecked1049.symm bfs1049 scores1049 margin1049)
  (scoresOn_cons decoded1050 (MostafaFinal.strict_of_compact code1050 adj1050 witness1050
    scaled1050 2 adjChecked1050.symm bfs1050 scores1050 margin1050)
  (scoresOn_cons decoded1051 (MostafaFinal.strict_of_compact code1051 adj1051 witness1051
    scaled1051 2 adjChecked1051.symm bfs1051 scores1051 margin1051)
  (scoresOn_cons decoded1052 (MostafaFinal.strict_of_compact code1052 adj1052 witness1052
    scaled1052 2 adjChecked1052.symm bfs1052 scores1052 margin1052)
  (scoresOn_cons decoded1053 (MostafaFinal.strict_of_compact code1053 adj1053 witness1053
    scaled1053 2 adjChecked1053.symm bfs1053 scores1053 margin1053)
  (scoresOn_cons decoded1054 (MostafaFinal.strict_of_compact code1054 adj1054 witness1054
    scaled1054 2 adjChecked1054.symm bfs1054 scores1054 margin1054)
  (scoresOn_cons decoded1055 (MostafaFinal.strict_of_compact code1055 adj1055 witness1055
    scaled1055 6 adjChecked1055.symm bfs1055 scores1055 margin1055)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1044N12
