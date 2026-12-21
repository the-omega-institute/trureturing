/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At852N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 852 through 863. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At852N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code852 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 1, 3].get⟩

private def adj852 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 8, 9], [7, 8, 11], [1, 5], [4, 6], [5, 7], [3, 6], [2, 3], [2, 10], [9, 11], [3, 10]]

private def witness852 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled852 : Vector Nat 12 := #v[0, 114, 122, 95, 53, 40, 41, 54, 55, 41, 25, 32]

private theorem bfs852 : bfsCheck 12 (adjData adj852) (witnessData witness852) = true := Eq.refl true

private theorem scores852 : scoresCheck 12 6 (witnessData witness852) scaled852.toList = true := Eq.refl true

private theorem margin852 : marginCheck 12 (adjData adj852) scaled852.toList = true := Eq.refl true

private def vertices852 : Vector code852.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code852.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code852.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code852.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code852.extra 4))⟩]

private def edges852 : List (code852.Vertex × code852.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code852.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code852.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code852.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code852.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code852.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code852.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code852.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code852.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code852.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code852.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code852.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code852.extra 4))⟩, Sum.inl 3)]

private theorem increasing852 : MostafaCompact.increasing (vertices852.toList.map (vertexKey code852)) = true := Eq.refl true

private theorem verticesChecked852 : (letI := codeOrder code852; vertexVector code852.Vertex) = vertices852 :=
  vertexVector_of_increasing code852 vertices852 increasing852

private theorem edgesChecked852 : ((orderedEdges code852) == edges852) = true := Eq.refl true

private theorem adjRaw852 : ((predecessorsFrom code852 vertices852 edges852).toList == adj852.toList) = true := Eq.refl true

private theorem adjChecked852 : (letI := codeOrder code852; indexedPredecessors code852.graph) = adj852 := by
  rw [← predecessorsFrom_eq, verticesChecked852, beq_iff_eq.mp edgesChecked852]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw852)

private theorem serial852 : serialCode code852 = [16, 288, 308, 561, 563] := Eq.refl [16, 288, 308, 561, 563]

private theorem decoded852 : decodeKey 4 [16, 288, 308, 561, 563] = some code852 := by
  rw [← serial852]
  exact decodeKey_serial code852 (by decide) (by decide +kernel)

private def code853 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 2, 2].get⟩

private def adj853 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 8, 10], [7, 9, 11], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [3, 8], [2, 11], [3, 10]]

private def witness853 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled853 : Vector Nat 12 := #v[0, 38, 36, 26, 20, 16, 16, 18, 13, 11, 13, 11]

private theorem bfs853 : bfsCheck 12 (adjData adj853) (witnessData witness853) = true := Eq.refl true

private theorem scores853 : scoresCheck 12 2 (witnessData witness853) scaled853.toList = true := Eq.refl true

private theorem margin853 : marginCheck 12 (adjData adj853) scaled853.toList = true := Eq.refl true

private def vertices853 : Vector code853.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code853.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code853.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code853.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code853.extra 4))⟩]

private def edges853 : List (code853.Vertex × code853.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code853.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code853.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code853.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code853.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code853.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code853.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code853.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code853.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code853.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code853.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code853.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code853.extra 4))⟩, Sum.inl 3)]

private theorem increasing853 : MostafaCompact.increasing (vertices853.toList.map (vertexKey code853)) = true := Eq.refl true

private theorem verticesChecked853 : (letI := codeOrder code853; vertexVector code853.Vertex) = vertices853 :=
  vertexVector_of_increasing code853 vertices853 increasing853

private theorem edgesChecked853 : ((orderedEdges code853) == edges853) = true := Eq.refl true

private theorem adjRaw853 : ((predecessorsFrom code853 vertices853 edges853).toList == adj853.toList) = true := Eq.refl true

private theorem adjChecked853 : (letI := codeOrder code853; indexedPredecessors code853.graph) = adj853 := by
  rw [← predecessorsFrom_eq, verticesChecked853, beq_iff_eq.mp edgesChecked853]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw853)

private theorem serial853 : serialCode code853 = [16, 288, 308, 562, 562] := Eq.refl [16, 288, 308, 562, 562]

private theorem decoded853 : decodeKey 4 [16, 288, 308, 562, 562] = some code853 := by
  rw [← serial853]
  exact decodeKey_serial code853 (by decide) (by decide +kernel)

private def code854 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 0, 3].get⟩

private def adj854 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 8, 11], [1, 5], [4, 6], [5, 7], [6, 8], [3, 7], [2, 10], [9, 11], [3, 10]]

private def witness854 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled854 : Vector Nat 12 := #v[0, 41, 45, 39, 20, 13, 11, 15, 22, 10, 2, 8]

private theorem bfs854 : bfsCheck 12 (adjData adj854) (witnessData witness854) = true := Eq.refl true

private theorem scores854 : scoresCheck 12 2 (witnessData witness854) scaled854.toList = true := Eq.refl true

private theorem margin854 : marginCheck 12 (adjData adj854) scaled854.toList = true := Eq.refl true

private def vertices854 : Vector code854.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code854.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code854.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code854.extra 4))⟩]

private def edges854 : List (code854.Vertex × code854.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code854.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code854.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code854.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code854.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code854.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code854.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code854.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code854.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code854.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code854.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code854.extra 4))⟩, Sum.inl 3)]

private theorem increasing854 : MostafaCompact.increasing (vertices854.toList.map (vertexKey code854)) = true := Eq.refl true

private theorem verticesChecked854 : (letI := codeOrder code854; vertexVector code854.Vertex) = vertices854 :=
  vertexVector_of_increasing code854 vertices854 increasing854

private theorem edgesChecked854 : ((orderedEdges code854) == edges854) = true := Eq.refl true

private theorem adjRaw854 : ((predecessorsFrom code854 vertices854 edges854).toList == adj854.toList) = true := Eq.refl true

private theorem adjChecked854 : (letI := codeOrder code854; indexedPredecessors code854.graph) = adj854 := by
  rw [← predecessorsFrom_eq, verticesChecked854, beq_iff_eq.mp edgesChecked854]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw854)

private theorem serial854 : serialCode code854 = [16, 288, 309, 560, 563] := Eq.refl [16, 288, 309, 560, 563]

private theorem decoded854 : decodeKey 4 [16, 288, 309, 560, 563] = some code854 := by
  rw [← serial854]
  exact decodeKey_serial code854 (by decide) (by decide +kernel)

private def code855 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 1, 2].get⟩

private def adj855 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 9, 11], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [3, 7], [2, 11], [3, 10]]

private def witness855 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled855 : Vector Nat 12 := #v[0, 40, 36, 28, 22, 17, 15, 16, 16, 20, 9, 7]

private theorem bfs855 : bfsCheck 12 (adjData adj855) (witnessData witness855) = true := Eq.refl true

private theorem scores855 : scoresCheck 12 2 (witnessData witness855) scaled855.toList = true := Eq.refl true

private theorem margin855 : marginCheck 12 (adjData adj855) scaled855.toList = true := Eq.refl true

private def vertices855 : Vector code855.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code855.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code855.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code855.extra 4))⟩]

private def edges855 : List (code855.Vertex × code855.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code855.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code855.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code855.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code855.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code855.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code855.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code855.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code855.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code855.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code855.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code855.extra 4))⟩, Sum.inl 3)]

private theorem increasing855 : MostafaCompact.increasing (vertices855.toList.map (vertexKey code855)) = true := Eq.refl true

private theorem verticesChecked855 : (letI := codeOrder code855; vertexVector code855.Vertex) = vertices855 :=
  vertexVector_of_increasing code855 vertices855 increasing855

private theorem edgesChecked855 : ((orderedEdges code855) == edges855) = true := Eq.refl true

private theorem adjRaw855 : ((predecessorsFrom code855 vertices855 edges855).toList == adj855.toList) = true := Eq.refl true

private theorem adjChecked855 : (letI := codeOrder code855; indexedPredecessors code855.graph) = adj855 := by
  rw [← predecessorsFrom_eq, verticesChecked855, beq_iff_eq.mp edgesChecked855]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw855)

private theorem serial855 : serialCode code855 = [16, 288, 309, 561, 562] := Eq.refl [16, 288, 309, 561, 562]

private theorem decoded855 : decodeKey 4 [16, 288, 309, 561, 562] = some code855 := by
  rw [← serial855]
  exact decodeKey_serial code855 (by decide) (by decide +kernel)

private def code856 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 0, 2].get⟩

private def adj856 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 10, 11], [1, 5], [4, 6], [5, 7], [6, 8], [7, 11], [2, 10], [3, 9], [3, 8]]

private def witness856 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled856 : Vector Nat 12 := #v[0, 42, 40, 35, 24, 18, 14, 14, 18, 5, 4, 24]

private theorem bfs856 : bfsCheck 12 (adjData adj856) (witnessData witness856) = true := Eq.refl true

private theorem scores856 : scoresCheck 12 2 (witnessData witness856) scaled856.toList = true := Eq.refl true

private theorem margin856 : marginCheck 12 (adjData adj856) scaled856.toList = true := Eq.refl true

private def vertices856 : Vector code856.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code856.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code856.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code856.extra 2))⟩]

private def edges856 : List (code856.Vertex × code856.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code856.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code856.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code856.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code856.extra 4))⟩, Sum.inl 3)]

private theorem increasing856 : MostafaCompact.increasing (vertices856.toList.map (vertexKey code856)) = true := Eq.refl true

private theorem verticesChecked856 : (letI := codeOrder code856; vertexVector code856.Vertex) = vertices856 :=
  vertexVector_of_increasing code856 vertices856 increasing856

private theorem edgesChecked856 : ((orderedEdges code856) == edges856) = true := Eq.refl true

private theorem adjRaw856 : ((predecessorsFrom code856 vertices856 edges856).toList == adj856.toList) = true := Eq.refl true

private theorem adjChecked856 : (letI := codeOrder code856; indexedPredecessors code856.graph) = adj856 := by
  rw [← predecessorsFrom_eq, verticesChecked856, beq_iff_eq.mp edgesChecked856]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw856)

private theorem serial856 : serialCode code856 = [16, 288, 310, 560, 562] := Eq.refl [16, 288, 310, 560, 562]

private theorem decoded856 : decodeKey 4 [16, 288, 310, 560, 562] = some code856 := by
  rw [← serial856]
  exact decodeKey_serial code856 (by decide) (by decide +kernel)

private def code857 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 1, 1].get⟩

private def adj857 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 10, 11], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 11], [2, 3], [3, 9]]

private def witness857 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 3), (3, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 3), (2, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 3), (1, 1), (4, 2), (1, 1), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (5, 3), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (5, 3)], #v[(3, 1), (2, 1), (3, 1), (5, 3), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 2), (3, 1)], #v[(5, 1), (4, 1), (5, 3), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(6, 3), (5, 3), (4, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled857 : Vector Nat 12 := #v[0, 124, 103, 85, 76, 62, 52, 50, 34, 56, 34, 68]

private theorem bfs857 : bfsCheck 12 (adjData adj857) (witnessData witness857) = true := Eq.refl true

private theorem scores857 : scoresCheck 12 6 (witnessData witness857) scaled857.toList = true := Eq.refl true

private theorem margin857 : marginCheck 12 (adjData adj857) scaled857.toList = true := Eq.refl true

private def vertices857 : Vector code857.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code857.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code857.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code857.extra 2))⟩]

private def edges857 : List (code857.Vertex × code857.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code857.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code857.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code857.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code857.extra 4))⟩, Sum.inl 3)]

private theorem increasing857 : MostafaCompact.increasing (vertices857.toList.map (vertexKey code857)) = true := Eq.refl true

private theorem verticesChecked857 : (letI := codeOrder code857; vertexVector code857.Vertex) = vertices857 :=
  vertexVector_of_increasing code857 vertices857 increasing857

private theorem edgesChecked857 : ((orderedEdges code857) == edges857) = true := Eq.refl true

private theorem adjRaw857 : ((predecessorsFrom code857 vertices857 edges857).toList == adj857.toList) = true := Eq.refl true

private theorem adjChecked857 : (letI := codeOrder code857; indexedPredecessors code857.graph) = adj857 := by
  rw [← predecessorsFrom_eq, verticesChecked857, beq_iff_eq.mp edgesChecked857]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw857)

private theorem serial857 : serialCode code857 = [16, 288, 310, 561, 561] := Eq.refl [16, 288, 310, 561, 561]

private theorem decoded857 : decodeKey 4 [16, 288, 310, 561, 561] = some code857 := by
  rw [← serial857]
  exact decodeKey_serial code857 (by decide) (by decide +kernel)

private def code858 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 7, 0, 1].get⟩

private def adj858 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 9, 11], [1, 5], [4, 6], [5, 7], [6, 8], [7, 10], [2, 3], [8, 11], [3, 10]]

private def witness858 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (3, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled858 : Vector Nat 12 := #v[0, 42, 33, 29, 27, 23, 19, 17, 18, 0, 21, 25]

private theorem bfs858 : bfsCheck 12 (adjData adj858) (witnessData witness858) = true := Eq.refl true

private theorem scores858 : scoresCheck 12 2 (witnessData witness858) scaled858.toList = true := Eq.refl true

private theorem margin858 : marginCheck 12 (adjData adj858) scaled858.toList = true := Eq.refl true

private def vertices858 : Vector code858.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code858.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code858.extra 2))⟩]

private def edges858 : List (code858.Vertex × code858.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code858.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code858.extra 4))⟩, Sum.inl 3)]

private theorem increasing858 : MostafaCompact.increasing (vertices858.toList.map (vertexKey code858)) = true := Eq.refl true

private theorem verticesChecked858 : (letI := codeOrder code858; vertexVector code858.Vertex) = vertices858 :=
  vertexVector_of_increasing code858 vertices858 increasing858

private theorem edgesChecked858 : ((orderedEdges code858) == edges858) = true := Eq.refl true

private theorem adjRaw858 : ((predecessorsFrom code858 vertices858 edges858).toList == adj858.toList) = true := Eq.refl true

private theorem adjChecked858 : (letI := codeOrder code858; indexedPredecessors code858.graph) = adj858 := by
  rw [← predecessorsFrom_eq, verticesChecked858, beq_iff_eq.mp edgesChecked858]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw858)

private theorem serial858 : serialCode code858 = [16, 288, 311, 560, 561] := Eq.refl [16, 288, 311, 560, 561]

private theorem decoded858 : decodeKey 4 [16, 288, 311, 560, 561] = some code858 := by
  rw [← serial858]
  exact decodeKey_serial code858 (by decide) (by decide +kernel)

private def code859 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 0, 6].get⟩

private def adj859 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 5, 11], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness859 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 2), (5, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled859 : Vector Nat 12 := #v[0, 22, 40, 16, 40, 16, 25, 17, 10, 10, 17, 25]

private theorem bfs859 : bfsCheck 12 (adjData adj859) (witnessData witness859) = true := Eq.refl true

private theorem scores859 : scoresCheck 12 2 (witnessData witness859) scaled859.toList = true := Eq.refl true

private theorem margin859 : marginCheck 12 (adjData adj859) scaled859.toList = true := Eq.refl true

private def vertices859 : Vector code859.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code859.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code859.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code859.extra 4))⟩]

private def edges859 : List (code859.Vertex × code859.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code859.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code859.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code859.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code859.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inl 3)]

private theorem increasing859 : MostafaCompact.increasing (vertices859.toList.map (vertexKey code859)) = true := Eq.refl true

private theorem verticesChecked859 : (letI := codeOrder code859; vertexVector code859.Vertex) = vertices859 :=
  vertexVector_of_increasing code859 vertices859 increasing859

private theorem edgesChecked859 : ((orderedEdges code859) == edges859) = true := Eq.refl true

private theorem adjRaw859 : ((predecessorsFrom code859 vertices859 edges859).toList == adj859.toList) = true := Eq.refl true

private theorem adjChecked859 : (letI := codeOrder code859; indexedPredecessors code859.graph) = adj859 := by
  rw [← predecessorsFrom_eq, verticesChecked859, beq_iff_eq.mp edgesChecked859]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw859)

private theorem serial859 : serialCode code859 = [16, 289, 305, 560, 566] := Eq.refl [16, 289, 305, 560, 566]

private theorem decoded859 : decodeKey 4 [16, 289, 305, 560, 566] = some code859 := by
  rw [← serial859]
  exact decodeKey_serial code859 (by decide) (by decide +kernel)

private def code860 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 1, 5].get⟩

private def adj860 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [5, 6, 11], [1, 4], [2, 4], [2, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness860 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 3), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled860 : Vector Nat 12 := #v[0, 82, 107, 56, 107, 56, 43, 63, 41, 31, 41, 63]

private theorem bfs860 : bfsCheck 12 (adjData adj860) (witnessData witness860) = true := Eq.refl true

private theorem scores860 : scoresCheck 12 6 (witnessData witness860) scaled860.toList = true := Eq.refl true

private theorem margin860 : marginCheck 12 (adjData adj860) scaled860.toList = true := Eq.refl true

private def vertices860 : Vector code860.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code860.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code860.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code860.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code860.extra 4))⟩]

private def edges860 : List (code860.Vertex × code860.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code860.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code860.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code860.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code860.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code860.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code860.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code860.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code860.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code860.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code860.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code860.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inl 3)]

private theorem increasing860 : MostafaCompact.increasing (vertices860.toList.map (vertexKey code860)) = true := Eq.refl true

private theorem verticesChecked860 : (letI := codeOrder code860; vertexVector code860.Vertex) = vertices860 :=
  vertexVector_of_increasing code860 vertices860 increasing860

private theorem edgesChecked860 : ((orderedEdges code860) == edges860) = true := Eq.refl true

private theorem adjRaw860 : ((predecessorsFrom code860 vertices860 edges860).toList == adj860.toList) = true := Eq.refl true

private theorem adjChecked860 : (letI := codeOrder code860; indexedPredecessors code860.graph) = adj860 := by
  rw [← predecessorsFrom_eq, verticesChecked860, beq_iff_eq.mp edgesChecked860]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw860)

private theorem serial860 : serialCode code860 = [16, 289, 305, 561, 565] := Eq.refl [16, 289, 305, 561, 565]

private theorem decoded860 : decodeKey 4 [16, 289, 305, 561, 565] = some code860 := by
  rw [← serial860]
  exact decodeKey_serial code860 (by decide) (by decide +kernel)

private def code861 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 2, 4].get⟩

private def adj861 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 7, 11], [1, 4], [2, 7], [4, 6], [2, 9], [8, 10], [9, 11], [4, 10]]

private def witness861 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled861 : Vector Nat 12 := #v[0, 30, 33, 20, 33, 20, 11, 11, 17, 11, 11, 17]

private theorem bfs861 : bfsCheck 12 (adjData adj861) (witnessData witness861) = true := Eq.refl true

private theorem scores861 : scoresCheck 12 2 (witnessData witness861) scaled861.toList = true := Eq.refl true

private theorem margin861 : marginCheck 12 (adjData adj861) scaled861.toList = true := Eq.refl true

private def vertices861 : Vector code861.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code861.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code861.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code861.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code861.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code861.extra 4))⟩]

private def edges861 : List (code861.Vertex × code861.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code861.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code861.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code861.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code861.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code861.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code861.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code861.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code861.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code861.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code861.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code861.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code861.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inl 3)]

private theorem increasing861 : MostafaCompact.increasing (vertices861.toList.map (vertexKey code861)) = true := Eq.refl true

private theorem verticesChecked861 : (letI := codeOrder code861; vertexVector code861.Vertex) = vertices861 :=
  vertexVector_of_increasing code861 vertices861 increasing861

private theorem edgesChecked861 : ((orderedEdges code861) == edges861) = true := Eq.refl true

private theorem adjRaw861 : ((predecessorsFrom code861 vertices861 edges861).toList == adj861.toList) = true := Eq.refl true

private theorem adjChecked861 : (letI := codeOrder code861; indexedPredecessors code861.graph) = adj861 := by
  rw [← predecessorsFrom_eq, verticesChecked861, beq_iff_eq.mp edgesChecked861]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw861)

private theorem serial861 : serialCode code861 = [16, 289, 305, 562, 564] := Eq.refl [16, 289, 305, 562, 564]

private theorem decoded861 : decodeKey 4 [16, 289, 305, 562, 564] = some code861 := by
  rw [← serial861]
  exact decodeKey_serial code861 (by decide) (by decide +kernel)

private def code862 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 3, 3].get⟩

private def adj862 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 9], [1, 2], [5, 8, 11], [1, 4], [2, 7], [6, 8], [4, 7], [2, 10], [9, 11], [4, 10]]

private def witness862 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (4, 3), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled862 : Vector Nat 12 := #v[0, 92, 99, 62, 99, 62, 41, 32, 41, 41, 32, 41]

private theorem bfs862 : bfsCheck 12 (adjData adj862) (witnessData witness862) = true := Eq.refl true

private theorem scores862 : scoresCheck 12 6 (witnessData witness862) scaled862.toList = true := Eq.refl true

private theorem margin862 : marginCheck 12 (adjData adj862) scaled862.toList = true := Eq.refl true

private def vertices862 : Vector code862.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code862.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code862.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code862.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code862.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code862.extra 4))⟩]

private def edges862 : List (code862.Vertex × code862.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code862.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code862.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code862.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code862.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code862.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code862.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code862.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code862.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code862.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code862.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code862.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code862.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code862.extra 4))⟩, Sum.inl 3)]

private theorem increasing862 : MostafaCompact.increasing (vertices862.toList.map (vertexKey code862)) = true := Eq.refl true

private theorem verticesChecked862 : (letI := codeOrder code862; vertexVector code862.Vertex) = vertices862 :=
  vertexVector_of_increasing code862 vertices862 increasing862

private theorem edgesChecked862 : ((orderedEdges code862) == edges862) = true := Eq.refl true

private theorem adjRaw862 : ((predecessorsFrom code862 vertices862 edges862).toList == adj862.toList) = true := Eq.refl true

private theorem adjChecked862 : (letI := codeOrder code862; indexedPredecessors code862.graph) = adj862 := by
  rw [← predecessorsFrom_eq, verticesChecked862, beq_iff_eq.mp edgesChecked862]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw862)

private theorem serial862 : serialCode code862 = [16, 289, 305, 563, 563] := Eq.refl [16, 289, 305, 563, 563]

private theorem decoded862 : decodeKey 4 [16, 289, 305, 563, 563] = some code862 := by
  rw [← serial862]
  exact decodeKey_serial code862 (by decide) (by decide +kernel)

private def code863 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 0, 5].get⟩

private def adj863 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 6, 11], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness863 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled863 : Vector Nat 12 := #v[0, 26, 45, 25, 40, 11, 17, 22, 12, 6, 10, 20]

private theorem bfs863 : bfsCheck 12 (adjData adj863) (witnessData witness863) = true := Eq.refl true

private theorem scores863 : scoresCheck 12 2 (witnessData witness863) scaled863.toList = true := Eq.refl true

private theorem margin863 : marginCheck 12 (adjData adj863) scaled863.toList = true := Eq.refl true

private def vertices863 : Vector code863.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code863.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code863.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code863.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code863.extra 4))⟩]

private def edges863 : List (code863.Vertex × code863.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code863.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code863.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code863.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code863.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code863.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code863.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code863.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code863.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code863.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code863.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code863.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inl 3)]

private theorem increasing863 : MostafaCompact.increasing (vertices863.toList.map (vertexKey code863)) = true := Eq.refl true

private theorem verticesChecked863 : (letI := codeOrder code863; vertexVector code863.Vertex) = vertices863 :=
  vertexVector_of_increasing code863 vertices863 increasing863

private theorem edgesChecked863 : ((orderedEdges code863) == edges863) = true := Eq.refl true

private theorem adjRaw863 : ((predecessorsFrom code863 vertices863 edges863).toList == adj863.toList) = true := Eq.refl true

private theorem adjChecked863 : (letI := codeOrder code863; indexedPredecessors code863.graph) = adj863 := by
  rw [← predecessorsFrom_eq, verticesChecked863, beq_iff_eq.mp edgesChecked863]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw863)

private theorem serial863 : serialCode code863 = [16, 289, 306, 560, 565] := Eq.refl [16, 289, 306, 560, 565]

private theorem decoded863 : decodeKey 4 [16, 289, 306, 560, 565] = some code863 := by
  rw [← serial863]
  exact decodeKey_serial code863 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 852).take 12 = [[16, 288, 308, 561, 563], [16, 288, 308, 562, 562], [16, 288, 309, 560, 563], [16, 288, 309, 561, 562], [16, 288, 310, 560, 562], [16, 288, 310, 561, 561], [16, 288, 311, 560, 561], [16, 289, 305, 560, 566], [16, 289, 305, 561, 565], [16, 289, 305, 562, 564], [16, 289, 305, 563, 563], [16, 289, 306, 560, 565]] :=
  Eq.refl [[16, 288, 308, 561, 563], [16, 288, 308, 562, 562], [16, 288, 309, 560, 563], [16, 288, 309, 561, 562], [16, 288, 310, 560, 562], [16, 288, 310, 561, 561], [16, 288, 311, 560, 561], [16, 289, 305, 560, 566], [16, 289, 305, 561, 565], [16, 289, 305, 562, 564], [16, 289, 305, 563, 563], [16, 289, 306, 560, 565]]

theorem slice852 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 852 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded852 (MostafaFinal.strict_of_compact code852 adj852 witness852
    scaled852 6 adjChecked852.symm bfs852 scores852 margin852)
  (scoresOn_cons decoded853 (MostafaFinal.strict_of_compact code853 adj853 witness853
    scaled853 2 adjChecked853.symm bfs853 scores853 margin853)
  (scoresOn_cons decoded854 (MostafaFinal.strict_of_compact code854 adj854 witness854
    scaled854 2 adjChecked854.symm bfs854 scores854 margin854)
  (scoresOn_cons decoded855 (MostafaFinal.strict_of_compact code855 adj855 witness855
    scaled855 2 adjChecked855.symm bfs855 scores855 margin855)
  (scoresOn_cons decoded856 (MostafaFinal.strict_of_compact code856 adj856 witness856
    scaled856 2 adjChecked856.symm bfs856 scores856 margin856)
  (scoresOn_cons decoded857 (MostafaFinal.strict_of_compact code857 adj857 witness857
    scaled857 6 adjChecked857.symm bfs857 scores857 margin857)
  (scoresOn_cons decoded858 (MostafaFinal.strict_of_compact code858 adj858 witness858
    scaled858 2 adjChecked858.symm bfs858 scores858 margin858)
  (scoresOn_cons decoded859 (MostafaFinal.strict_of_compact code859 adj859 witness859
    scaled859 2 adjChecked859.symm bfs859 scores859 margin859)
  (scoresOn_cons decoded860 (MostafaFinal.strict_of_compact code860 adj860 witness860
    scaled860 6 adjChecked860.symm bfs860 scores860 margin860)
  (scoresOn_cons decoded861 (MostafaFinal.strict_of_compact code861 adj861 witness861
    scaled861 2 adjChecked861.symm bfs861 scores861 margin861)
  (scoresOn_cons decoded862 (MostafaFinal.strict_of_compact code862 adj862 witness862
    scaled862 6 adjChecked862.symm bfs862 scores862 margin862)
  (scoresOn_cons decoded863 (MostafaFinal.strict_of_compact code863 adj863 witness863
    scaled863 2 adjChecked863.symm bfs863 scores863 margin863)
  (scoresOn_nil 4)))))))))))))

end Orbit4At852N12Extra
