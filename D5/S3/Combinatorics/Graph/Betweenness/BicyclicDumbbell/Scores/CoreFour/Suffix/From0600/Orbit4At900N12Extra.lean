/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At900N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 900 through 911. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At900N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code900 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 1, 2].get⟩

private def adj900 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 10], [8, 9, 11], [2, 6], [5, 7], [6, 8], [4, 7], [3, 4], [3, 11], [4, 10]]

private def witness900 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled900 : Vector Nat 12 := #v[0, 20, 51, 39, 23, 21, 15, 13, 15, 15, 10, 6]

private theorem bfs900 : bfsCheck 12 (adjData adj900) (witnessData witness900) = true := Eq.refl true

private theorem scores900 : scoresCheck 12 2 (witnessData witness900) scaled900.toList = true := Eq.refl true

private theorem margin900 : marginCheck 12 (adjData adj900) scaled900.toList = true := Eq.refl true

private def vertices900 : Vector code900.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code900.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code900.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code900.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code900.extra 4))⟩]

private def edges900 : List (code900.Vertex × code900.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code900.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code900.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code900.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code900.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code900.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code900.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code900.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code900.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code900.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code900.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code900.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code900.extra 4))⟩, Sum.inl 3)]

private theorem increasing900 : MostafaCompact.increasing (vertices900.toList.map (vertexKey code900)) = true := Eq.refl true

private theorem verticesChecked900 : (letI := codeOrder code900; vertexVector code900.Vertex) = vertices900 :=
  vertexVector_of_increasing code900 vertices900 increasing900

private theorem edgesChecked900 : ((orderedEdges code900) == edges900) = true := Eq.refl true

private theorem adjRaw900 : ((predecessorsFrom code900 vertices900 edges900).toList == adj900.toList) = true := Eq.refl true

private theorem adjChecked900 : (letI := codeOrder code900; indexedPredecessors code900.graph) = adj900 := by
  rw [← predecessorsFrom_eq, verticesChecked900, beq_iff_eq.mp edgesChecked900]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw900)

private theorem serial900 : serialCode code900 = [17, 288, 308, 561, 562] := Eq.refl [17, 288, 308, 561, 562]

private theorem decoded900 : decodeKey 4 [17, 288, 308, 561, 562] = some code900 := by
  rw [← serial900]
  exact decodeKey_serial code900 (by decide) (by decide +kernel)

private def code901 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 0, 2].get⟩

private def adj901 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 9, 11], [2, 6], [5, 7], [6, 8], [7, 9], [4, 8], [3, 11], [4, 10]]

private def witness901 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled901 : Vector Nat 12 := #v[0, 60, 159, 128, 98, 69, 47, 35, 39, 57, 17, 11]

private theorem bfs901 : bfsCheck 12 (adjData adj901) (witnessData witness901) = true := Eq.refl true

private theorem scores901 : scoresCheck 12 6 (witnessData witness901) scaled901.toList = true := Eq.refl true

private theorem margin901 : marginCheck 12 (adjData adj901) scaled901.toList = true := Eq.refl true

private def vertices901 : Vector code901.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code901.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code901.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code901.extra 4))⟩]

private def edges901 : List (code901.Vertex × code901.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code901.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code901.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code901.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code901.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code901.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code901.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code901.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code901.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code901.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code901.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code901.extra 4))⟩, Sum.inl 3)]

private theorem increasing901 : MostafaCompact.increasing (vertices901.toList.map (vertexKey code901)) = true := Eq.refl true

private theorem verticesChecked901 : (letI := codeOrder code901; vertexVector code901.Vertex) = vertices901 :=
  vertexVector_of_increasing code901 vertices901 increasing901

private theorem edgesChecked901 : ((orderedEdges code901) == edges901) = true := Eq.refl true

private theorem adjRaw901 : ((predecessorsFrom code901 vertices901 edges901).toList == adj901.toList) = true := Eq.refl true

private theorem adjChecked901 : (letI := codeOrder code901; indexedPredecessors code901.graph) = adj901 := by
  rw [← predecessorsFrom_eq, verticesChecked901, beq_iff_eq.mp edgesChecked901]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw901)

private theorem serial901 : serialCode code901 = [17, 288, 309, 560, 562] := Eq.refl [17, 288, 309, 560, 562]

private theorem decoded901 : decodeKey 4 [17, 288, 309, 560, 562] = some code901 := by
  rw [← serial901]
  exact decodeKey_serial code901 (by decide) (by decide +kernel)

private def code902 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 1, 1].get⟩

private def adj902 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [9, 10, 11], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [4, 8], [3, 4]]

private def witness902 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (6, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled902 : Vector Nat 12 := #v[0, 20, 52, 35, 23, 26, 20, 16, 14, 10, 16, 10]

private theorem bfs902 : bfsCheck 12 (adjData adj902) (witnessData witness902) = true := Eq.refl true

private theorem scores902 : scoresCheck 12 2 (witnessData witness902) scaled902.toList = true := Eq.refl true

private theorem margin902 : marginCheck 12 (adjData adj902) scaled902.toList = true := Eq.refl true

private def vertices902 : Vector code902.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code902.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code902.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code902.extra 4))⟩]

private def edges902 : List (code902.Vertex × code902.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code902.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code902.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code902.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code902.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code902.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code902.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code902.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code902.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code902.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code902.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code902.extra 4))⟩, Sum.inl 3)]

private theorem increasing902 : MostafaCompact.increasing (vertices902.toList.map (vertexKey code902)) = true := Eq.refl true

private theorem verticesChecked902 : (letI := codeOrder code902; vertexVector code902.Vertex) = vertices902 :=
  vertexVector_of_increasing code902 vertices902 increasing902

private theorem edgesChecked902 : ((orderedEdges code902) == edges902) = true := Eq.refl true

private theorem adjRaw902 : ((predecessorsFrom code902 vertices902 edges902).toList == adj902.toList) = true := Eq.refl true

private theorem adjChecked902 : (letI := codeOrder code902; indexedPredecessors code902.graph) = adj902 := by
  rw [← predecessorsFrom_eq, verticesChecked902, beq_iff_eq.mp edgesChecked902]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw902)

private theorem serial902 : serialCode code902 = [17, 288, 309, 561, 561] := Eq.refl [17, 288, 309, 561, 561]

private theorem decoded902 : decodeKey 4 [17, 288, 309, 561, 561] = some code902 := by
  rw [← serial902]
  exact decodeKey_serial code902 (by decide) (by decide +kernel)

private def code903 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 6, 0, 1].get⟩

private def adj903 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 10, 11], [2, 6], [5, 7], [6, 8], [7, 9], [8, 11], [3, 4], [4, 9]]

private def witness903 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled903 : Vector Nat 12 := #v[0, 20, 53, 35, 27, 27, 21, 16, 13, 15, 0, 21]

private theorem bfs903 : bfsCheck 12 (adjData adj903) (witnessData witness903) = true := Eq.refl true

private theorem scores903 : scoresCheck 12 2 (witnessData witness903) scaled903.toList = true := Eq.refl true

private theorem margin903 : marginCheck 12 (adjData adj903) scaled903.toList = true := Eq.refl true

private def vertices903 : Vector code903.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code903.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code903.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code903.extra 2))⟩]

private def edges903 : List (code903.Vertex × code903.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code903.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code903.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code903.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code903.extra 4))⟩, Sum.inl 3)]

private theorem increasing903 : MostafaCompact.increasing (vertices903.toList.map (vertexKey code903)) = true := Eq.refl true

private theorem verticesChecked903 : (letI := codeOrder code903; vertexVector code903.Vertex) = vertices903 :=
  vertexVector_of_increasing code903 vertices903 increasing903

private theorem edgesChecked903 : ((orderedEdges code903) == edges903) = true := Eq.refl true

private theorem adjRaw903 : ((predecessorsFrom code903 vertices903 edges903).toList == adj903.toList) = true := Eq.refl true

private theorem adjChecked903 : (letI := codeOrder code903; indexedPredecessors code903.graph) = adj903 := by
  rw [← predecessorsFrom_eq, verticesChecked903, beq_iff_eq.mp edgesChecked903]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw903)

private theorem serial903 : serialCode code903 = [17, 288, 310, 560, 561] := Eq.refl [17, 288, 310, 560, 561]

private theorem decoded903 : decodeKey 4 [17, 288, 310, 560, 561] = some code903 := by
  rw [← serial903]
  exact decodeKey_serial code903 (by decide) (by decide +kernel)

private def code904 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 0, 5].get⟩

private def adj904 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 6, 11], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness904 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled904 : Vector Nat 12 := #v[0, 20, 38, 37, 21, 37, 21, 21, 11, 6, 11, 21]

private theorem bfs904 : bfsCheck 12 (adjData adj904) (witnessData witness904) = true := Eq.refl true

private theorem scores904 : scoresCheck 12 2 (witnessData witness904) scaled904.toList = true := Eq.refl true

private theorem margin904 : marginCheck 12 (adjData adj904) scaled904.toList = true := Eq.refl true

private def vertices904 : Vector code904.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code904.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code904.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code904.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code904.extra 4))⟩]

private def edges904 : List (code904.Vertex × code904.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code904.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code904.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code904.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code904.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code904.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code904.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code904.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code904.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code904.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code904.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code904.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inl 3)]

private theorem increasing904 : MostafaCompact.increasing (vertices904.toList.map (vertexKey code904)) = true := Eq.refl true

private theorem verticesChecked904 : (letI := codeOrder code904; vertexVector code904.Vertex) = vertices904 :=
  vertexVector_of_increasing code904 vertices904 increasing904

private theorem edgesChecked904 : ((orderedEdges code904) == edges904) = true := Eq.refl true

private theorem adjRaw904 : ((predecessorsFrom code904 vertices904 edges904).toList == adj904.toList) = true := Eq.refl true

private theorem adjChecked904 : (letI := codeOrder code904; indexedPredecessors code904.graph) = adj904 := by
  rw [← predecessorsFrom_eq, verticesChecked904, beq_iff_eq.mp edgesChecked904]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw904)

private theorem serial904 : serialCode code904 = [17, 289, 305, 560, 565] := Eq.refl [17, 289, 305, 560, 565]

private theorem decoded904 : decodeKey 4 [17, 289, 305, 560, 565] = some code904 := by
  rw [← serial904]
  exact decodeKey_serial code904 (by decide) (by decide +kernel)

private def code905 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 1, 4].get⟩

private def adj905 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [6, 7, 11], [2, 5], [3, 5], [3, 9], [8, 10], [9, 11], [5, 10]]

private def witness905 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled905 : Vector Nat 12 := #v[0, 20, 42, 33, 23, 33, 23, 10, 16, 8, 8, 16]

private theorem bfs905 : bfsCheck 12 (adjData adj905) (witnessData witness905) = true := Eq.refl true

private theorem scores905 : scoresCheck 12 2 (witnessData witness905) scaled905.toList = true := Eq.refl true

private theorem margin905 : marginCheck 12 (adjData adj905) scaled905.toList = true := Eq.refl true

private def vertices905 : Vector code905.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code905.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code905.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code905.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code905.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code905.extra 4))⟩]

private def edges905 : List (code905.Vertex × code905.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code905.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code905.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code905.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code905.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code905.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code905.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code905.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code905.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code905.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code905.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code905.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code905.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inl 3)]

private theorem increasing905 : MostafaCompact.increasing (vertices905.toList.map (vertexKey code905)) = true := Eq.refl true

private theorem verticesChecked905 : (letI := codeOrder code905; vertexVector code905.Vertex) = vertices905 :=
  vertexVector_of_increasing code905 vertices905 increasing905

private theorem edgesChecked905 : ((orderedEdges code905) == edges905) = true := Eq.refl true

private theorem adjRaw905 : ((predecessorsFrom code905 vertices905 edges905).toList == adj905.toList) = true := Eq.refl true

private theorem adjChecked905 : (letI := codeOrder code905; indexedPredecessors code905.graph) = adj905 := by
  rw [← predecessorsFrom_eq, verticesChecked905, beq_iff_eq.mp edgesChecked905]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw905)

private theorem serial905 : serialCode code905 = [17, 289, 305, 561, 564] := Eq.refl [17, 289, 305, 561, 564]

private theorem decoded905 : decodeKey 4 [17, 289, 305, 561, 564] = some code905 := by
  rw [← serial905]
  exact decodeKey_serial code905 (by decide) (by decide +kernel)

private def code906 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 2, 3].get⟩

private def adj906 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 8, 11], [2, 5], [3, 8], [5, 7], [3, 10], [9, 11], [5, 10]]

private def witness906 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled906 : Vector Nat 12 := #v[0, 20, 44, 31, 24, 31, 24, 8, 8, 12, 8, 12]

private theorem bfs906 : bfsCheck 12 (adjData adj906) (witnessData witness906) = true := Eq.refl true

private theorem scores906 : scoresCheck 12 2 (witnessData witness906) scaled906.toList = true := Eq.refl true

private theorem margin906 : marginCheck 12 (adjData adj906) scaled906.toList = true := Eq.refl true

private def vertices906 : Vector code906.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code906.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code906.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code906.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code906.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code906.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code906.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code906.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code906.extra 4))⟩]

private def edges906 : List (code906.Vertex × code906.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code906.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code906.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code906.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code906.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code906.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code906.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code906.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code906.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code906.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code906.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code906.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code906.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code906.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code906.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code906.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code906.extra 4))⟩, Sum.inl 3)]

private theorem increasing906 : MostafaCompact.increasing (vertices906.toList.map (vertexKey code906)) = true := Eq.refl true

private theorem verticesChecked906 : (letI := codeOrder code906; vertexVector code906.Vertex) = vertices906 :=
  vertexVector_of_increasing code906 vertices906 increasing906

private theorem edgesChecked906 : ((orderedEdges code906) == edges906) = true := Eq.refl true

private theorem adjRaw906 : ((predecessorsFrom code906 vertices906 edges906).toList == adj906.toList) = true := Eq.refl true

private theorem adjChecked906 : (letI := codeOrder code906; indexedPredecessors code906.graph) = adj906 := by
  rw [← predecessorsFrom_eq, verticesChecked906, beq_iff_eq.mp edgesChecked906]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw906)

private theorem serial906 : serialCode code906 = [17, 289, 305, 562, 563] := Eq.refl [17, 289, 305, 562, 563]

private theorem decoded906 : decodeKey 4 [17, 289, 305, 562, 563] = some code906 := by
  rw [← serial906]
  exact decodeKey_serial code906 (by decide) (by decide +kernel)

private def code907 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 0, 4].get⟩

private def adj907 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 7, 11], [2, 7], [5, 6], [3, 9], [8, 10], [9, 11], [5, 10]]

private def witness907 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 3), (6, 3), (5, 3), (3, 2), (4, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled907 : Vector Nat 12 := #v[0, 60, 125, 130, 92, 106, 45, 52, 52, 21, 17, 44]

private theorem bfs907 : bfsCheck 12 (adjData adj907) (witnessData witness907) = true := Eq.refl true

private theorem scores907 : scoresCheck 12 6 (witnessData witness907) scaled907.toList = true := Eq.refl true

private theorem margin907 : marginCheck 12 (adjData adj907) scaled907.toList = true := Eq.refl true

private def vertices907 : Vector code907.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code907.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code907.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code907.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code907.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code907.extra 4))⟩]

private def edges907 : List (code907.Vertex × code907.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code907.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code907.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code907.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code907.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code907.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code907.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code907.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code907.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code907.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code907.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code907.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code907.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inl 3)]

private theorem increasing907 : MostafaCompact.increasing (vertices907.toList.map (vertexKey code907)) = true := Eq.refl true

private theorem verticesChecked907 : (letI := codeOrder code907; vertexVector code907.Vertex) = vertices907 :=
  vertexVector_of_increasing code907 vertices907 increasing907

private theorem edgesChecked907 : ((orderedEdges code907) == edges907) = true := Eq.refl true

private theorem adjRaw907 : ((predecessorsFrom code907 vertices907 edges907).toList == adj907.toList) = true := Eq.refl true

private theorem adjChecked907 : (letI := codeOrder code907; indexedPredecessors code907.graph) = adj907 := by
  rw [← predecessorsFrom_eq, verticesChecked907, beq_iff_eq.mp edgesChecked907]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw907)

private theorem serial907 : serialCode code907 = [17, 289, 306, 560, 564] := Eq.refl [17, 289, 306, 560, 564]

private theorem decoded907 : decodeKey 4 [17, 289, 306, 560, 564] = some code907 := by
  rw [← serial907]
  exact decodeKey_serial code907 (by decide) (by decide +kernel)

private def code908 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 1, 3].get⟩

private def adj908 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [7, 8, 11], [2, 7], [5, 6], [3, 5], [3, 10], [9, 11], [5, 10]]

private def witness908 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled908 : Vector Nat 12 := #v[0, 20, 44, 35, 28, 27, 20, 20, 10, 13, 6, 9]

private theorem bfs908 : bfsCheck 12 (adjData adj908) (witnessData witness908) = true := Eq.refl true

private theorem scores908 : scoresCheck 12 2 (witnessData witness908) scaled908.toList = true := Eq.refl true

private theorem margin908 : marginCheck 12 (adjData adj908) scaled908.toList = true := Eq.refl true

private def vertices908 : Vector code908.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code908.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code908.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code908.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code908.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code908.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code908.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code908.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code908.extra 4))⟩]

private def edges908 : List (code908.Vertex × code908.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code908.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code908.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code908.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code908.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code908.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code908.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code908.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code908.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code908.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code908.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code908.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code908.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code908.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code908.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code908.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code908.extra 4))⟩, Sum.inl 3)]

private theorem increasing908 : MostafaCompact.increasing (vertices908.toList.map (vertexKey code908)) = true := Eq.refl true

private theorem verticesChecked908 : (letI := codeOrder code908; vertexVector code908.Vertex) = vertices908 :=
  vertexVector_of_increasing code908 vertices908 increasing908

private theorem edgesChecked908 : ((orderedEdges code908) == edges908) = true := Eq.refl true

private theorem adjRaw908 : ((predecessorsFrom code908 vertices908 edges908).toList == adj908.toList) = true := Eq.refl true

private theorem adjChecked908 : (letI := codeOrder code908; indexedPredecessors code908.graph) = adj908 := by
  rw [← predecessorsFrom_eq, verticesChecked908, beq_iff_eq.mp edgesChecked908]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw908)

private theorem serial908 : serialCode code908 = [17, 289, 306, 561, 563] := Eq.refl [17, 289, 306, 561, 563]

private theorem decoded908 : decodeKey 4 [17, 289, 306, 561, 563] = some code908 := by
  rw [← serial908]
  exact decodeKey_serial code908 (by decide) (by decide +kernel)

private def code909 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 2, 2].get⟩

private def adj909 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 10], [2, 3], [7, 9, 11], [2, 7], [5, 6], [3, 9], [5, 8], [3, 11], [5, 10]]

private def witness909 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 3), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (4, 3), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 3), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled909 : Vector Nat 12 := #v[0, 60, 136, 100, 86, 76, 64, 62, 31, 25, 31, 25]

private theorem bfs909 : bfsCheck 12 (adjData adj909) (witnessData witness909) = true := Eq.refl true

private theorem scores909 : scoresCheck 12 6 (witnessData witness909) scaled909.toList = true := Eq.refl true

private theorem margin909 : marginCheck 12 (adjData adj909) scaled909.toList = true := Eq.refl true

private def vertices909 : Vector code909.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code909.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code909.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code909.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code909.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code909.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code909.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code909.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code909.extra 4))⟩]

private def edges909 : List (code909.Vertex × code909.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code909.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code909.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code909.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code909.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code909.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code909.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code909.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code909.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code909.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code909.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code909.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code909.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code909.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code909.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code909.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code909.extra 4))⟩, Sum.inl 3)]

private theorem increasing909 : MostafaCompact.increasing (vertices909.toList.map (vertexKey code909)) = true := Eq.refl true

private theorem verticesChecked909 : (letI := codeOrder code909; vertexVector code909.Vertex) = vertices909 :=
  vertexVector_of_increasing code909 vertices909 increasing909

private theorem edgesChecked909 : ((orderedEdges code909) == edges909) = true := Eq.refl true

private theorem adjRaw909 : ((predecessorsFrom code909 vertices909 edges909).toList == adj909.toList) = true := Eq.refl true

private theorem adjChecked909 : (letI := codeOrder code909; indexedPredecessors code909.graph) = adj909 := by
  rw [← predecessorsFrom_eq, verticesChecked909, beq_iff_eq.mp edgesChecked909]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw909)

private theorem serial909 : serialCode code909 = [17, 289, 306, 562, 562] := Eq.refl [17, 289, 306, 562, 562]

private theorem decoded909 : decodeKey 4 [17, 289, 306, 562, 562] = some code909 := by
  rw [← serial909]
  exact decodeKey_serial code909 (by decide) (by decide +kernel)

private def code910 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 0, 3].get⟩

private def adj910 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 8, 11], [2, 7], [6, 8], [5, 7], [3, 10], [9, 11], [5, 10]]

private def witness910 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled910 : Vector Nat 12 := #v[0, 20, 45, 43, 35, 31, 14, 13, 15, 11, 2, 7]

private theorem bfs910 : bfsCheck 12 (adjData adj910) (witnessData witness910) = true := Eq.refl true

private theorem scores910 : scoresCheck 12 2 (witnessData witness910) scaled910.toList = true := Eq.refl true

private theorem margin910 : marginCheck 12 (adjData adj910) scaled910.toList = true := Eq.refl true

private def vertices910 : Vector code910.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code910.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code910.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code910.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code910.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code910.extra 4))⟩]

private def edges910 : List (code910.Vertex × code910.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code910.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code910.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code910.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code910.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code910.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code910.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code910.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code910.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code910.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code910.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code910.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code910.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code910.extra 4))⟩, Sum.inl 3)]

private theorem increasing910 : MostafaCompact.increasing (vertices910.toList.map (vertexKey code910)) = true := Eq.refl true

private theorem verticesChecked910 : (letI := codeOrder code910; vertexVector code910.Vertex) = vertices910 :=
  vertexVector_of_increasing code910 vertices910 increasing910

private theorem edgesChecked910 : ((orderedEdges code910) == edges910) = true := Eq.refl true

private theorem adjRaw910 : ((predecessorsFrom code910 vertices910 edges910).toList == adj910.toList) = true := Eq.refl true

private theorem adjChecked910 : (letI := codeOrder code910; indexedPredecessors code910.graph) = adj910 := by
  rw [← predecessorsFrom_eq, verticesChecked910, beq_iff_eq.mp edgesChecked910]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw910)

private theorem serial910 : serialCode code910 = [17, 289, 307, 560, 563] := Eq.refl [17, 289, 307, 560, 563]

private theorem decoded910 : decodeKey 4 [17, 289, 307, 560, 563] = some code910 := by
  rw [← serial910]
  exact decodeKey_serial code910 (by decide) (by decide +kernel)

private def code911 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 1, 2].get⟩

private def adj911 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 10], [2, 3], [8, 9, 11], [2, 7], [6, 8], [5, 7], [3, 5], [3, 11], [5, 10]]

private def witness911 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled911 : Vector Nat 12 := #v[0, 20, 47, 35, 33, 21, 19, 17, 17, 11, 10, 6]

private theorem bfs911 : bfsCheck 12 (adjData adj911) (witnessData witness911) = true := Eq.refl true

private theorem scores911 : scoresCheck 12 2 (witnessData witness911) scaled911.toList = true := Eq.refl true

private theorem margin911 : marginCheck 12 (adjData adj911) scaled911.toList = true := Eq.refl true

private def vertices911 : Vector code911.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code911.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code911.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code911.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code911.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code911.extra 4))⟩]

private def edges911 : List (code911.Vertex × code911.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code911.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code911.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code911.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code911.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code911.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code911.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code911.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code911.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code911.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code911.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code911.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code911.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code911.extra 4))⟩, Sum.inl 3)]

private theorem increasing911 : MostafaCompact.increasing (vertices911.toList.map (vertexKey code911)) = true := Eq.refl true

private theorem verticesChecked911 : (letI := codeOrder code911; vertexVector code911.Vertex) = vertices911 :=
  vertexVector_of_increasing code911 vertices911 increasing911

private theorem edgesChecked911 : ((orderedEdges code911) == edges911) = true := Eq.refl true

private theorem adjRaw911 : ((predecessorsFrom code911 vertices911 edges911).toList == adj911.toList) = true := Eq.refl true

private theorem adjChecked911 : (letI := codeOrder code911; indexedPredecessors code911.graph) = adj911 := by
  rw [← predecessorsFrom_eq, verticesChecked911, beq_iff_eq.mp edgesChecked911]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw911)

private theorem serial911 : serialCode code911 = [17, 289, 307, 561, 562] := Eq.refl [17, 289, 307, 561, 562]

private theorem decoded911 : decodeKey 4 [17, 289, 307, 561, 562] = some code911 := by
  rw [← serial911]
  exact decodeKey_serial code911 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 900).take 12 = [[17, 288, 308, 561, 562], [17, 288, 309, 560, 562], [17, 288, 309, 561, 561], [17, 288, 310, 560, 561], [17, 289, 305, 560, 565], [17, 289, 305, 561, 564], [17, 289, 305, 562, 563], [17, 289, 306, 560, 564], [17, 289, 306, 561, 563], [17, 289, 306, 562, 562], [17, 289, 307, 560, 563], [17, 289, 307, 561, 562]] :=
  Eq.refl [[17, 288, 308, 561, 562], [17, 288, 309, 560, 562], [17, 288, 309, 561, 561], [17, 288, 310, 560, 561], [17, 289, 305, 560, 565], [17, 289, 305, 561, 564], [17, 289, 305, 562, 563], [17, 289, 306, 560, 564], [17, 289, 306, 561, 563], [17, 289, 306, 562, 562], [17, 289, 307, 560, 563], [17, 289, 307, 561, 562]]

theorem slice900 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 900 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded900 (MostafaFinal.strict_of_compact code900 adj900 witness900
    scaled900 2 adjChecked900.symm bfs900 scores900 margin900)
  (scoresOn_cons decoded901 (MostafaFinal.strict_of_compact code901 adj901 witness901
    scaled901 6 adjChecked901.symm bfs901 scores901 margin901)
  (scoresOn_cons decoded902 (MostafaFinal.strict_of_compact code902 adj902 witness902
    scaled902 2 adjChecked902.symm bfs902 scores902 margin902)
  (scoresOn_cons decoded903 (MostafaFinal.strict_of_compact code903 adj903 witness903
    scaled903 2 adjChecked903.symm bfs903 scores903 margin903)
  (scoresOn_cons decoded904 (MostafaFinal.strict_of_compact code904 adj904 witness904
    scaled904 2 adjChecked904.symm bfs904 scores904 margin904)
  (scoresOn_cons decoded905 (MostafaFinal.strict_of_compact code905 adj905 witness905
    scaled905 2 adjChecked905.symm bfs905 scores905 margin905)
  (scoresOn_cons decoded906 (MostafaFinal.strict_of_compact code906 adj906 witness906
    scaled906 2 adjChecked906.symm bfs906 scores906 margin906)
  (scoresOn_cons decoded907 (MostafaFinal.strict_of_compact code907 adj907 witness907
    scaled907 6 adjChecked907.symm bfs907 scores907 margin907)
  (scoresOn_cons decoded908 (MostafaFinal.strict_of_compact code908 adj908 witness908
    scaled908 2 adjChecked908.symm bfs908 scores908 margin908)
  (scoresOn_cons decoded909 (MostafaFinal.strict_of_compact code909 adj909 witness909
    scaled909 6 adjChecked909.symm bfs909 scores909 margin909)
  (scoresOn_cons decoded910 (MostafaFinal.strict_of_compact code910 adj910 witness910
    scaled910 2 adjChecked910.symm bfs910 scores910 margin910)
  (scoresOn_cons decoded911 (MostafaFinal.strict_of_compact code911 adj911 witness911
    scaled911 2 adjChecked911.symm bfs911 scores911 margin911)
  (scoresOn_nil 4)))))))))))))

end Orbit4At900N12Extra
