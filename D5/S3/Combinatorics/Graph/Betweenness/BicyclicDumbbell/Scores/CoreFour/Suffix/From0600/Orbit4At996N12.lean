/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At996N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 996 through 1007. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At996N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code996 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 1, 6].get⟩

private def adj996 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 7], [5, 6, 12], [1, 5], [3, 4], [2, 3], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness996 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled996 : Vector Nat 13 := #v[0, 34, 49, 40, 13, 15, 21, 30, 22, 16, 14, 18, 26]

private theorem bfs996 : bfsCheck 13 (adjData adj996) (witnessData witness996) = true := Eq.refl true

private theorem scores996 : scoresCheck 13 2 (witnessData witness996) scaled996.toList = true := Eq.refl true

private theorem margin996 : marginCheck 13 (adjData adj996) scaled996.toList = true := Eq.refl true

private def vertices996 : Vector code996.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code996.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code996.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code996.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code996.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code996.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code996.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code996.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code996.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code996.extra 4))⟩]

private def edges996 : List (code996.Vertex × code996.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code996.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code996.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code996.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code996.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code996.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code996.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code996.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code996.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code996.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code996.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code996.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code996.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code996.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code996.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code996.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code996.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code996.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code996.extra 4))⟩, Sum.inl 3)]

private theorem increasing996 : MostafaCompact.increasing (vertices996.toList.map (vertexKey code996)) = true := Eq.refl true

private theorem verticesChecked996 : (letI := codeOrder code996; vertexVector code996.Vertex) = vertices996 :=
  vertexVector_of_increasing code996 vertices996 increasing996

private theorem edgesChecked996 : ((orderedEdges code996) == edges996) = true := Eq.refl true

private theorem adjRaw996 : ((predecessorsFrom code996 vertices996 edges996).toList == adj996.toList) = true := Eq.refl true

private theorem adjChecked996 : (letI := codeOrder code996; indexedPredecessors code996.graph) = adj996 := by
  rw [← predecessorsFrom_eq, verticesChecked996, beq_iff_eq.mp edgesChecked996]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw996)

private theorem serial996 : serialCode code996 = [16, 288, 306, 561, 566] := Eq.refl [16, 288, 306, 561, 566]

private theorem decoded996 : decodeKey 4 [16, 288, 306, 561, 566] = some code996 := by
  rw [← serial996]
  exact decodeKey_serial code996 (by decide) (by decide +kernel)

private def code997 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 2, 5].get⟩

private def adj997 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 7, 12], [1, 5], [3, 4], [2, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness997 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled997 : Vector Nat 13 := #v[0, 36, 44, 36, 19, 19, 16, 14, 26, 19, 15, 16, 22]

private theorem bfs997 : bfsCheck 13 (adjData adj997) (witnessData witness997) = true := Eq.refl true

private theorem scores997 : scoresCheck 13 2 (witnessData witness997) scaled997.toList = true := Eq.refl true

private theorem margin997 : marginCheck 13 (adjData adj997) scaled997.toList = true := Eq.refl true

private def vertices997 : Vector code997.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code997.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code997.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code997.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code997.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code997.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code997.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code997.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code997.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code997.extra 4))⟩]

private def edges997 : List (code997.Vertex × code997.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code997.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code997.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code997.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code997.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code997.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code997.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code997.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code997.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code997.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code997.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code997.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code997.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code997.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code997.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code997.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code997.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code997.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code997.extra 4))⟩, Sum.inl 3)]

private theorem increasing997 : MostafaCompact.increasing (vertices997.toList.map (vertexKey code997)) = true := Eq.refl true

private theorem verticesChecked997 : (letI := codeOrder code997; vertexVector code997.Vertex) = vertices997 :=
  vertexVector_of_increasing code997 vertices997 increasing997

private theorem edgesChecked997 : ((orderedEdges code997) == edges997) = true := Eq.refl true

private theorem adjRaw997 : ((predecessorsFrom code997 vertices997 edges997).toList == adj997.toList) = true := Eq.refl true

private theorem adjChecked997 : (letI := codeOrder code997; indexedPredecessors code997.graph) = adj997 := by
  rw [← predecessorsFrom_eq, verticesChecked997, beq_iff_eq.mp edgesChecked997]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw997)

private theorem serial997 : serialCode code997 = [16, 288, 306, 562, 565] := Eq.refl [16, 288, 306, 562, 565]

private theorem decoded997 : decodeKey 4 [16, 288, 306, 562, 565] = some code997 := by
  rw [← serial997]
  exact decodeKey_serial code997 (by decide) (by decide +kernel)

private def code998 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 3, 4].get⟩

private def adj998 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 9], [5, 8, 12], [1, 5], [3, 4], [2, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [3, 11]]

private def witness998 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled998 : Vector Nat 13 := #v[0, 37, 44, 36, 20, 20, 18, 14, 15, 22, 16, 14, 18]

private theorem bfs998 : bfsCheck 13 (adjData adj998) (witnessData witness998) = true := Eq.refl true

private theorem scores998 : scoresCheck 13 2 (witnessData witness998) scaled998.toList = true := Eq.refl true

private theorem margin998 : marginCheck 13 (adjData adj998) scaled998.toList = true := Eq.refl true

private def vertices998 : Vector code998.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code998.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code998.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code998.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code998.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code998.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code998.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code998.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code998.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code998.extra 4))⟩]

private def edges998 : List (code998.Vertex × code998.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code998.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code998.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code998.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code998.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code998.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code998.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code998.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code998.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code998.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code998.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code998.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code998.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code998.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code998.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code998.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code998.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code998.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code998.extra 4))⟩, Sum.inl 3)]

private theorem increasing998 : MostafaCompact.increasing (vertices998.toList.map (vertexKey code998)) = true := Eq.refl true

private theorem verticesChecked998 : (letI := codeOrder code998; vertexVector code998.Vertex) = vertices998 :=
  vertexVector_of_increasing code998 vertices998 increasing998

private theorem edgesChecked998 : ((orderedEdges code998) == edges998) = true := Eq.refl true

private theorem adjRaw998 : ((predecessorsFrom code998 vertices998 edges998).toList == adj998.toList) = true := Eq.refl true

private theorem adjChecked998 : (letI := codeOrder code998; indexedPredecessors code998.graph) = adj998 := by
  rw [← predecessorsFrom_eq, verticesChecked998, beq_iff_eq.mp edgesChecked998]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw998)

private theorem serial998 : serialCode code998 = [16, 288, 306, 563, 564] := Eq.refl [16, 288, 306, 563, 564]

private theorem decoded998 : decodeKey 4 [16, 288, 306, 563, 564] = some code998 := by
  rw [← serial998]
  exact decodeKey_serial code998 (by decide) (by decide +kernel)

private def code999 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 0, 6].get⟩

private def adj999 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 6, 12], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness999 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 3), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled999 : Vector Nat 13 := #v[0, 114, 179, 152, 29, 23, 48, 90, 60, 35, 32, 54, 84]

private theorem bfs999 : bfsCheck 13 (adjData adj999) (witnessData witness999) = true := Eq.refl true

private theorem scores999 : scoresCheck 13 6 (witnessData witness999) scaled999.toList = true := Eq.refl true

private theorem margin999 : marginCheck 13 (adjData adj999) scaled999.toList = true := Eq.refl true

private def vertices999 : Vector code999.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code999.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code999.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code999.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code999.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code999.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code999.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code999.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code999.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code999.extra 4))⟩]

private def edges999 : List (code999.Vertex × code999.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code999.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code999.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code999.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code999.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code999.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code999.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code999.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code999.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code999.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code999.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code999.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code999.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code999.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code999.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code999.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code999.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code999.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code999.extra 4))⟩, Sum.inl 3)]

private theorem increasing999 : MostafaCompact.increasing (vertices999.toList.map (vertexKey code999)) = true := Eq.refl true

private theorem verticesChecked999 : (letI := codeOrder code999; vertexVector code999.Vertex) = vertices999 :=
  vertexVector_of_increasing code999 vertices999 increasing999

private theorem edgesChecked999 : ((orderedEdges code999) == edges999) = true := Eq.refl true

private theorem adjRaw999 : ((predecessorsFrom code999 vertices999 edges999).toList == adj999.toList) = true := Eq.refl true

private theorem adjChecked999 : (letI := codeOrder code999; indexedPredecessors code999.graph) = adj999 := by
  rw [← predecessorsFrom_eq, verticesChecked999, beq_iff_eq.mp edgesChecked999]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw999)

private theorem serial999 : serialCode code999 = [16, 288, 307, 560, 566] := Eq.refl [16, 288, 307, 560, 566]

private theorem decoded999 : decodeKey 4 [16, 288, 307, 560, 566] = some code999 := by
  rw [← serial999]
  exact decodeKey_serial code999 (by decide) (by decide +kernel)

private def code1000 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 1, 5].get⟩

private def adj1000 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 7, 8], [6, 7, 12], [1, 5], [4, 6], [3, 5], [2, 3], [2, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness1000 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1000 : Vector Nat 13 := #v[0, 38, 52, 41, 14, 12, 16, 24, 26, 17, 12, 14, 22]

private theorem bfs1000 : bfsCheck 13 (adjData adj1000) (witnessData witness1000) = true := Eq.refl true

private theorem scores1000 : scoresCheck 13 2 (witnessData witness1000) scaled1000.toList = true := Eq.refl true

private theorem margin1000 : marginCheck 13 (adjData adj1000) scaled1000.toList = true := Eq.refl true

private def vertices1000 : Vector code1000.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1000.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1000.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1000.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1000.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1000.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1000.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1000.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1000.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1000.extra 4))⟩]

private def edges1000 : List (code1000.Vertex × code1000.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1000.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1000.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1000.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1000.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1000.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1000.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1000.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1000.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1000.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1000.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1000.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1000.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1000.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1000.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1000.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1000.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1000.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1000.extra 4))⟩, Sum.inl 3)]

private theorem increasing1000 : MostafaCompact.increasing (vertices1000.toList.map (vertexKey code1000)) = true := Eq.refl true

private theorem verticesChecked1000 : (letI := codeOrder code1000; vertexVector code1000.Vertex) = vertices1000 :=
  vertexVector_of_increasing code1000 vertices1000 increasing1000

private theorem edgesChecked1000 : ((orderedEdges code1000) == edges1000) = true := Eq.refl true

private theorem adjRaw1000 : ((predecessorsFrom code1000 vertices1000 edges1000).toList == adj1000.toList) = true := Eq.refl true

private theorem adjChecked1000 : (letI := codeOrder code1000; indexedPredecessors code1000.graph) = adj1000 := by
  rw [← predecessorsFrom_eq, verticesChecked1000, beq_iff_eq.mp edgesChecked1000]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1000)

private theorem serial1000 : serialCode code1000 = [16, 288, 307, 561, 565] := Eq.refl [16, 288, 307, 561, 565]

private theorem decoded1000 : decodeKey 4 [16, 288, 307, 561, 565] = some code1000 := by
  rw [← serial1000]
  exact decodeKey_serial code1000 (by decide) (by decide +kernel)

private def code1001 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 2, 4].get⟩

private def adj1001 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 8, 12], [1, 5], [4, 6], [3, 5], [2, 8], [3, 7], [2, 10], [9, 11], [10, 12], [3, 11]]

private def witness1001 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (4, 2), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 3), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 3), (5, 3), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1001 : Vector Nat 13 := #v[0, 119, 141, 108, 57, 51, 58, 57, 51, 67, 48, 42, 53]

private theorem bfs1001 : bfsCheck 13 (adjData adj1001) (witnessData witness1001) = true := Eq.refl true

private theorem scores1001 : scoresCheck 13 6 (witnessData witness1001) scaled1001.toList = true := Eq.refl true

private theorem margin1001 : marginCheck 13 (adjData adj1001) scaled1001.toList = true := Eq.refl true

private def vertices1001 : Vector code1001.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1001.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1001.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1001.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1001.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1001.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1001.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1001.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1001.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1001.extra 4))⟩]

private def edges1001 : List (code1001.Vertex × code1001.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1001.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1001.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1001.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1001.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1001.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1001.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1001.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1001.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1001.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1001.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1001.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1001.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1001.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1001.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1001.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1001.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1001.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1001.extra 4))⟩, Sum.inl 3)]

private theorem increasing1001 : MostafaCompact.increasing (vertices1001.toList.map (vertexKey code1001)) = true := Eq.refl true

private theorem verticesChecked1001 : (letI := codeOrder code1001; vertexVector code1001.Vertex) = vertices1001 :=
  vertexVector_of_increasing code1001 vertices1001 increasing1001

private theorem edgesChecked1001 : ((orderedEdges code1001) == edges1001) = true := Eq.refl true

private theorem adjRaw1001 : ((predecessorsFrom code1001 vertices1001 edges1001).toList == adj1001.toList) = true := Eq.refl true

private theorem adjChecked1001 : (letI := codeOrder code1001; indexedPredecessors code1001.graph) = adj1001 := by
  rw [← predecessorsFrom_eq, verticesChecked1001, beq_iff_eq.mp edgesChecked1001]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1001)

private theorem serial1001 : serialCode code1001 = [16, 288, 307, 562, 564] := Eq.refl [16, 288, 307, 562, 564]

private theorem decoded1001 : decodeKey 4 [16, 288, 307, 562, 564] = some code1001 := by
  rw [← serial1001]
  exact decodeKey_serial code1001 (by decide) (by decide +kernel)

private def code1002 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 3, 3].get⟩

private def adj1002 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 7, 10], [6, 9, 12], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [3, 8], [2, 11], [10, 12], [3, 11]]

private def witness1002 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1002 : Vector Nat 13 := #v[0, 40, 45, 33, 20, 18, 20, 19, 15, 15, 19, 15, 15]

private theorem bfs1002 : bfsCheck 13 (adjData adj1002) (witnessData witness1002) = true := Eq.refl true

private theorem scores1002 : scoresCheck 13 2 (witnessData witness1002) scaled1002.toList = true := Eq.refl true

private theorem margin1002 : marginCheck 13 (adjData adj1002) scaled1002.toList = true := Eq.refl true

private def vertices1002 : Vector code1002.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1002.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1002.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1002.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1002.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1002.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1002.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1002.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1002.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1002.extra 4))⟩]

private def edges1002 : List (code1002.Vertex × code1002.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1002.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1002.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1002.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1002.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1002.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1002.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1002.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1002.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1002.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1002.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1002.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1002.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1002.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1002.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1002.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1002.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1002.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1002.extra 4))⟩, Sum.inl 3)]

private theorem increasing1002 : MostafaCompact.increasing (vertices1002.toList.map (vertexKey code1002)) = true := Eq.refl true

private theorem verticesChecked1002 : (letI := codeOrder code1002; vertexVector code1002.Vertex) = vertices1002 :=
  vertexVector_of_increasing code1002 vertices1002 increasing1002

private theorem edgesChecked1002 : ((orderedEdges code1002) == edges1002) = true := Eq.refl true

private theorem adjRaw1002 : ((predecessorsFrom code1002 vertices1002 edges1002).toList == adj1002.toList) = true := Eq.refl true

private theorem adjChecked1002 : (letI := codeOrder code1002; indexedPredecessors code1002.graph) = adj1002 := by
  rw [← predecessorsFrom_eq, verticesChecked1002, beq_iff_eq.mp edgesChecked1002]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1002)

private theorem serial1002 : serialCode code1002 = [16, 288, 307, 563, 563] := Eq.refl [16, 288, 307, 563, 563]

private theorem decoded1002 : decodeKey 4 [16, 288, 307, 563, 563] = some code1002 := by
  rw [← serial1002]
  exact decodeKey_serial code1002 (by decide) (by decide +kernel)

private def code1003 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 0, 5].get⟩

private def adj1003 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 7, 12], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness1003 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1003 : Vector Nat 13 := #v[0, 43, 59, 51, 15, 8, 11, 21, 25, 13, 6, 11, 23]

private theorem bfs1003 : bfsCheck 13 (adjData adj1003) (witnessData witness1003) = true := Eq.refl true

private theorem scores1003 : scoresCheck 13 2 (witnessData witness1003) scaled1003.toList = true := Eq.refl true

private theorem margin1003 : marginCheck 13 (adjData adj1003) scaled1003.toList = true := Eq.refl true

private def vertices1003 : Vector code1003.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1003.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1003.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1003.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1003.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1003.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1003.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1003.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1003.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1003.extra 4))⟩]

private def edges1003 : List (code1003.Vertex × code1003.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1003.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1003.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1003.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1003.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1003.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1003.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1003.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1003.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1003.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1003.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1003.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1003.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1003.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1003.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1003.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1003.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1003.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1003.extra 4))⟩, Sum.inl 3)]

private theorem increasing1003 : MostafaCompact.increasing (vertices1003.toList.map (vertexKey code1003)) = true := Eq.refl true

private theorem verticesChecked1003 : (letI := codeOrder code1003; vertexVector code1003.Vertex) = vertices1003 :=
  vertexVector_of_increasing code1003 vertices1003 increasing1003

private theorem edgesChecked1003 : ((orderedEdges code1003) == edges1003) = true := Eq.refl true

private theorem adjRaw1003 : ((predecessorsFrom code1003 vertices1003 edges1003).toList == adj1003.toList) = true := Eq.refl true

private theorem adjChecked1003 : (letI := codeOrder code1003; indexedPredecessors code1003.graph) = adj1003 := by
  rw [← predecessorsFrom_eq, verticesChecked1003, beq_iff_eq.mp edgesChecked1003]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1003)

private theorem serial1003 : serialCode code1003 = [16, 288, 308, 560, 565] := Eq.refl [16, 288, 308, 560, 565]

private theorem decoded1003 : decodeKey 4 [16, 288, 308, 560, 565] = some code1003 := by
  rw [← serial1003]
  exact decodeKey_serial code1003 (by decide) (by decide +kernel)

private def code1004 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 1, 4].get⟩

private def adj1004 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 8, 9], [7, 8, 12], [1, 5], [4, 6], [5, 7], [3, 6], [2, 3], [2, 10], [9, 11], [10, 12], [3, 11]]

private def witness1004 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1004 : Vector Nat 13 := #v[0, 43, 51, 41, 19, 14, 15, 21, 24, 20, 12, 10, 16]

private theorem bfs1004 : bfsCheck 13 (adjData adj1004) (witnessData witness1004) = true := Eq.refl true

private theorem scores1004 : scoresCheck 13 2 (witnessData witness1004) scaled1004.toList = true := Eq.refl true

private theorem margin1004 : marginCheck 13 (adjData adj1004) scaled1004.toList = true := Eq.refl true

private def vertices1004 : Vector code1004.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1004.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1004.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1004.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1004.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1004.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1004.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1004.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1004.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1004.extra 4))⟩]

private def edges1004 : List (code1004.Vertex × code1004.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1004.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1004.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1004.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1004.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1004.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1004.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1004.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1004.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1004.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1004.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1004.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1004.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1004.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1004.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1004.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1004.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1004.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1004.extra 4))⟩, Sum.inl 3)]

private theorem increasing1004 : MostafaCompact.increasing (vertices1004.toList.map (vertexKey code1004)) = true := Eq.refl true

private theorem verticesChecked1004 : (letI := codeOrder code1004; vertexVector code1004.Vertex) = vertices1004 :=
  vertexVector_of_increasing code1004 vertices1004 increasing1004

private theorem edgesChecked1004 : ((orderedEdges code1004) == edges1004) = true := Eq.refl true

private theorem adjRaw1004 : ((predecessorsFrom code1004 vertices1004 edges1004).toList == adj1004.toList) = true := Eq.refl true

private theorem adjChecked1004 : (letI := codeOrder code1004; indexedPredecessors code1004.graph) = adj1004 := by
  rw [← predecessorsFrom_eq, verticesChecked1004, beq_iff_eq.mp edgesChecked1004]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1004)

private theorem serial1004 : serialCode code1004 = [16, 288, 308, 561, 564] := Eq.refl [16, 288, 308, 561, 564]

private theorem decoded1004 : decodeKey 4 [16, 288, 308, 561, 564] = some code1004 := by
  rw [← serial1004]
  exact decodeKey_serial code1004 (by decide) (by decide +kernel)

private def code1005 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 2, 3].get⟩

private def adj1005 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 8, 10], [7, 9, 12], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [3, 8], [2, 11], [10, 12], [3, 11]]

private def witness1005 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1005 : Vector Nat 13 := #v[0, 43, 45, 33, 22, 18, 18, 21, 18, 16, 18, 14, 14]

private theorem bfs1005 : bfsCheck 13 (adjData adj1005) (witnessData witness1005) = true := Eq.refl true

private theorem scores1005 : scoresCheck 13 2 (witnessData witness1005) scaled1005.toList = true := Eq.refl true

private theorem margin1005 : marginCheck 13 (adjData adj1005) scaled1005.toList = true := Eq.refl true

private def vertices1005 : Vector code1005.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1005.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1005.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1005.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1005.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1005.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1005.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1005.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1005.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1005.extra 4))⟩]

private def edges1005 : List (code1005.Vertex × code1005.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1005.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1005.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1005.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1005.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1005.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1005.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1005.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1005.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1005.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1005.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1005.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1005.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1005.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1005.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1005.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1005.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1005.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1005.extra 4))⟩, Sum.inl 3)]

private theorem increasing1005 : MostafaCompact.increasing (vertices1005.toList.map (vertexKey code1005)) = true := Eq.refl true

private theorem verticesChecked1005 : (letI := codeOrder code1005; vertexVector code1005.Vertex) = vertices1005 :=
  vertexVector_of_increasing code1005 vertices1005 increasing1005

private theorem edgesChecked1005 : ((orderedEdges code1005) == edges1005) = true := Eq.refl true

private theorem adjRaw1005 : ((predecessorsFrom code1005 vertices1005 edges1005).toList == adj1005.toList) = true := Eq.refl true

private theorem adjChecked1005 : (letI := codeOrder code1005; indexedPredecessors code1005.graph) = adj1005 := by
  rw [← predecessorsFrom_eq, verticesChecked1005, beq_iff_eq.mp edgesChecked1005]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1005)

private theorem serial1005 : serialCode code1005 = [16, 288, 308, 562, 563] := Eq.refl [16, 288, 308, 562, 563]

private theorem decoded1005 : decodeKey 4 [16, 288, 308, 562, 563] = some code1005 := by
  rw [← serial1005]
  exact decodeKey_serial code1005 (by decide) (by decide +kernel)

private def code1006 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 0, 4].get⟩

private def adj1006 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 8, 12], [1, 5], [4, 6], [5, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [3, 11]]

private def witness1006 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1006 : Vector Nat 13 := #v[0, 141, 173, 152, 66, 41, 35, 51, 78, 57, 23, 20, 51]

private theorem bfs1006 : bfsCheck 13 (adjData adj1006) (witnessData witness1006) = true := Eq.refl true

private theorem scores1006 : scoresCheck 13 6 (witnessData witness1006) scaled1006.toList = true := Eq.refl true

private theorem margin1006 : marginCheck 13 (adjData adj1006) scaled1006.toList = true := Eq.refl true

private def vertices1006 : Vector code1006.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1006.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1006.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1006.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1006.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1006.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1006.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1006.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1006.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1006.extra 4))⟩]

private def edges1006 : List (code1006.Vertex × code1006.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1006.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1006.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1006.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1006.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1006.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1006.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1006.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1006.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1006.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1006.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1006.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1006.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1006.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1006.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1006.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1006.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1006.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1006.extra 4))⟩, Sum.inl 3)]

private theorem increasing1006 : MostafaCompact.increasing (vertices1006.toList.map (vertexKey code1006)) = true := Eq.refl true

private theorem verticesChecked1006 : (letI := codeOrder code1006; vertexVector code1006.Vertex) = vertices1006 :=
  vertexVector_of_increasing code1006 vertices1006 increasing1006

private theorem edgesChecked1006 : ((orderedEdges code1006) == edges1006) = true := Eq.refl true

private theorem adjRaw1006 : ((predecessorsFrom code1006 vertices1006 edges1006).toList == adj1006.toList) = true := Eq.refl true

private theorem adjChecked1006 : (letI := codeOrder code1006; indexedPredecessors code1006.graph) = adj1006 := by
  rw [← predecessorsFrom_eq, verticesChecked1006, beq_iff_eq.mp edgesChecked1006]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1006)

private theorem serial1006 : serialCode code1006 = [16, 288, 309, 560, 564] := Eq.refl [16, 288, 309, 560, 564]

private theorem decoded1006 : decodeKey 4 [16, 288, 309, 560, 564] = some code1006 := by
  rw [← serial1006]
  exact decodeKey_serial code1006 (by decide) (by decide +kernel)

private def code1007 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 1, 3].get⟩

private def adj1007 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 9, 12], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [3, 7], [2, 11], [10, 12], [3, 11]]

private def witness1007 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1007 : Vector Nat 13 := #v[0, 46, 48, 39, 24, 18, 16, 18, 23, 24, 15, 9, 12]

private theorem bfs1007 : bfsCheck 13 (adjData adj1007) (witnessData witness1007) = true := Eq.refl true

private theorem scores1007 : scoresCheck 13 2 (witnessData witness1007) scaled1007.toList = true := Eq.refl true

private theorem margin1007 : marginCheck 13 (adjData adj1007) scaled1007.toList = true := Eq.refl true

private def vertices1007 : Vector code1007.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1007.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1007.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1007.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1007.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1007.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1007.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1007.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1007.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1007.extra 4))⟩]

private def edges1007 : List (code1007.Vertex × code1007.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1007.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1007.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1007.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1007.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1007.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1007.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1007.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1007.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1007.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1007.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1007.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1007.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1007.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1007.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1007.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1007.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1007.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1007.extra 4))⟩, Sum.inl 3)]

private theorem increasing1007 : MostafaCompact.increasing (vertices1007.toList.map (vertexKey code1007)) = true := Eq.refl true

private theorem verticesChecked1007 : (letI := codeOrder code1007; vertexVector code1007.Vertex) = vertices1007 :=
  vertexVector_of_increasing code1007 vertices1007 increasing1007

private theorem edgesChecked1007 : ((orderedEdges code1007) == edges1007) = true := Eq.refl true

private theorem adjRaw1007 : ((predecessorsFrom code1007 vertices1007 edges1007).toList == adj1007.toList) = true := Eq.refl true

private theorem adjChecked1007 : (letI := codeOrder code1007; indexedPredecessors code1007.graph) = adj1007 := by
  rw [← predecessorsFrom_eq, verticesChecked1007, beq_iff_eq.mp edgesChecked1007]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1007)

private theorem serial1007 : serialCode code1007 = [16, 288, 309, 561, 563] := Eq.refl [16, 288, 309, 561, 563]

private theorem decoded1007 : decodeKey 4 [16, 288, 309, 561, 563] = some code1007 := by
  rw [← serial1007]
  exact decodeKey_serial code1007 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 996).take 12 = [[16, 288, 306, 561, 566], [16, 288, 306, 562, 565], [16, 288, 306, 563, 564], [16, 288, 307, 560, 566], [16, 288, 307, 561, 565], [16, 288, 307, 562, 564], [16, 288, 307, 563, 563], [16, 288, 308, 560, 565], [16, 288, 308, 561, 564], [16, 288, 308, 562, 563], [16, 288, 309, 560, 564], [16, 288, 309, 561, 563]] :=
  Eq.refl [[16, 288, 306, 561, 566], [16, 288, 306, 562, 565], [16, 288, 306, 563, 564], [16, 288, 307, 560, 566], [16, 288, 307, 561, 565], [16, 288, 307, 562, 564], [16, 288, 307, 563, 563], [16, 288, 308, 560, 565], [16, 288, 308, 561, 564], [16, 288, 308, 562, 563], [16, 288, 309, 560, 564], [16, 288, 309, 561, 563]]

theorem slice996 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 996 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded996 (MostafaFinal.strict_of_compact code996 adj996 witness996
    scaled996 2 adjChecked996.symm bfs996 scores996 margin996)
  (scoresOn_cons decoded997 (MostafaFinal.strict_of_compact code997 adj997 witness997
    scaled997 2 adjChecked997.symm bfs997 scores997 margin997)
  (scoresOn_cons decoded998 (MostafaFinal.strict_of_compact code998 adj998 witness998
    scaled998 2 adjChecked998.symm bfs998 scores998 margin998)
  (scoresOn_cons decoded999 (MostafaFinal.strict_of_compact code999 adj999 witness999
    scaled999 6 adjChecked999.symm bfs999 scores999 margin999)
  (scoresOn_cons decoded1000 (MostafaFinal.strict_of_compact code1000 adj1000 witness1000
    scaled1000 2 adjChecked1000.symm bfs1000 scores1000 margin1000)
  (scoresOn_cons decoded1001 (MostafaFinal.strict_of_compact code1001 adj1001 witness1001
    scaled1001 6 adjChecked1001.symm bfs1001 scores1001 margin1001)
  (scoresOn_cons decoded1002 (MostafaFinal.strict_of_compact code1002 adj1002 witness1002
    scaled1002 2 adjChecked1002.symm bfs1002 scores1002 margin1002)
  (scoresOn_cons decoded1003 (MostafaFinal.strict_of_compact code1003 adj1003 witness1003
    scaled1003 2 adjChecked1003.symm bfs1003 scores1003 margin1003)
  (scoresOn_cons decoded1004 (MostafaFinal.strict_of_compact code1004 adj1004 witness1004
    scaled1004 2 adjChecked1004.symm bfs1004 scores1004 margin1004)
  (scoresOn_cons decoded1005 (MostafaFinal.strict_of_compact code1005 adj1005 witness1005
    scaled1005 2 adjChecked1005.symm bfs1005 scores1005 margin1005)
  (scoresOn_cons decoded1006 (MostafaFinal.strict_of_compact code1006 adj1006 witness1006
    scaled1006 6 adjChecked1006.symm bfs1006 scores1006 margin1006)
  (scoresOn_cons decoded1007 (MostafaFinal.strict_of_compact code1007 adj1007 witness1007
    scaled1007 2 adjChecked1007.symm bfs1007 scores1007 margin1007)
  (scoresOn_nil 4)))))))))))))

end Orbit4At996N12
