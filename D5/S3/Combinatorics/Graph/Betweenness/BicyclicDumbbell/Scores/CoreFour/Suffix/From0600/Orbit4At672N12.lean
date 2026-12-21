/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At672N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 672 through 683. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At672N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code672 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 1, 5].get⟩

private def adj672 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 4, 5], [1, 4, 9], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8]]

private def witness672 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (4, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled672 : Vector Nat 10 := #v[0, 63, 65, 65, 15, 45, 31, 24, 31, 45]

private theorem bfs672 : bfsCheck 10 (adjData adj672) (witnessData witness672) = true := Eq.refl true

private theorem scores672 : scoresCheck 10 6 (witnessData witness672) scaled672.toList = true := Eq.refl true

private theorem margin672 : marginCheck 10 (adjData adj672) scaled672.toList = true := Eq.refl true

private def vertices672 : Vector code672.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code672.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code672.extra 4))⟩]

private def edges672 : List (code672.Vertex × code672.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code672.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code672.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code672.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code672.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code672.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code672.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code672.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inl 3)]

private theorem increasing672 : MostafaCompact.increasing (vertices672.toList.map (vertexKey code672)) = true := Eq.refl true

private theorem verticesChecked672 : (letI := codeOrder code672; vertexVector code672.Vertex) = vertices672 :=
  vertexVector_of_increasing code672 vertices672 increasing672

private theorem edgesChecked672 : ((orderedEdges code672) == edges672) = true := Eq.refl true

private theorem adjRaw672 : ((predecessorsFrom code672 vertices672 edges672).toList == adj672.toList) = true := Eq.refl true

private theorem adjChecked672 : (letI := codeOrder code672; indexedPredecessors code672.graph) = adj672 := by
  rw [← predecessorsFrom_eq, verticesChecked672, beq_iff_eq.mp edgesChecked672]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw672)

private theorem serial672 : serialCode code672 = [16, 288, 304, 561, 565] := Eq.refl [16, 288, 304, 561, 565]

private theorem decoded672 : decodeKey 4 [16, 288, 304, 561, 565] = some code672 := by
  rw [← serial672]
  exact decodeKey_serial code672 (by decide) (by decide +kernel)

private def code673 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 2, 4].get⟩

private def adj673 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 5, 9], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [3, 8]]

private def witness673 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled673 : Vector Nat 10 := #v[0, 22, 22, 22, 5, 5, 12, 7, 7, 12]

private theorem bfs673 : bfsCheck 10 (adjData adj673) (witnessData witness673) = true := Eq.refl true

private theorem scores673 : scoresCheck 10 2 (witnessData witness673) scaled673.toList = true := Eq.refl true

private theorem margin673 : marginCheck 10 (adjData adj673) scaled673.toList = true := Eq.refl true

private def vertices673 : Vector code673.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code673.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code673.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code673.extra 4))⟩]

private def edges673 : List (code673.Vertex × code673.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code673.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code673.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code673.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code673.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code673.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code673.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code673.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code673.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inl 3)]

private theorem increasing673 : MostafaCompact.increasing (vertices673.toList.map (vertexKey code673)) = true := Eq.refl true

private theorem verticesChecked673 : (letI := codeOrder code673; vertexVector code673.Vertex) = vertices673 :=
  vertexVector_of_increasing code673 vertices673 increasing673

private theorem edgesChecked673 : ((orderedEdges code673) == edges673) = true := Eq.refl true

private theorem adjRaw673 : ((predecessorsFrom code673 vertices673 edges673).toList == adj673.toList) = true := Eq.refl true

private theorem adjChecked673 : (letI := codeOrder code673; indexedPredecessors code673.graph) = adj673 := by
  rw [← predecessorsFrom_eq, verticesChecked673, beq_iff_eq.mp edgesChecked673]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw673)

private theorem serial673 : serialCode code673 = [16, 288, 304, 562, 564] := Eq.refl [16, 288, 304, 562, 564]

private theorem decoded673 : decodeKey 4 [16, 288, 304, 562, 564] = some code673 := by
  rw [← serial673]
  exact decodeKey_serial code673 (by decide) (by decide +kernel)

private def code674 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 3, 3].get⟩

private def adj674 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 6, 9], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [3, 8]]

private def witness674 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled674 : Vector Nat 10 := #v[0, 70, 71, 71, 26, 16, 26, 26, 16, 26]

private theorem bfs674 : bfsCheck 10 (adjData adj674) (witnessData witness674) = true := Eq.refl true

private theorem scores674 : scoresCheck 10 6 (witnessData witness674) scaled674.toList = true := Eq.refl true

private theorem margin674 : marginCheck 10 (adjData adj674) scaled674.toList = true := Eq.refl true

private def vertices674 : Vector code674.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code674.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code674.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code674.extra 4))⟩]

private def edges674 : List (code674.Vertex × code674.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code674.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code674.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code674.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code674.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code674.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code674.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code674.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code674.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code674.extra 4))⟩, Sum.inl 3)]

private theorem increasing674 : MostafaCompact.increasing (vertices674.toList.map (vertexKey code674)) = true := Eq.refl true

private theorem verticesChecked674 : (letI := codeOrder code674; vertexVector code674.Vertex) = vertices674 :=
  vertexVector_of_increasing code674 vertices674 increasing674

private theorem edgesChecked674 : ((orderedEdges code674) == edges674) = true := Eq.refl true

private theorem adjRaw674 : ((predecessorsFrom code674 vertices674 edges674).toList == adj674.toList) = true := Eq.refl true

private theorem adjChecked674 : (letI := codeOrder code674; indexedPredecessors code674.graph) = adj674 := by
  rw [← predecessorsFrom_eq, verticesChecked674, beq_iff_eq.mp edgesChecked674]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw674)

private theorem serial674 : serialCode code674 = [16, 288, 304, 563, 563] := Eq.refl [16, 288, 304, 563, 563]

private theorem decoded674 : decodeKey 4 [16, 288, 304, 563, 563] = some code674 := by
  rw [← serial674]
  exact decodeKey_serial code674 (by decide) (by decide +kernel)

private def code675 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 0, 5].get⟩

private def adj675 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 4, 9], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8]]

private def witness675 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled675 : Vector Nat 10 := #v[0, 19, 28, 23, 6, 16, 10, 6, 8, 14]

private theorem bfs675 : bfsCheck 10 (adjData adj675) (witnessData witness675) = true := Eq.refl true

private theorem scores675 : scoresCheck 10 2 (witnessData witness675) scaled675.toList = true := Eq.refl true

private theorem margin675 : marginCheck 10 (adjData adj675) scaled675.toList = true := Eq.refl true

private def vertices675 : Vector code675.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code675.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code675.extra 4))⟩]

private def edges675 : List (code675.Vertex × code675.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code675.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code675.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code675.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code675.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code675.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code675.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code675.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inl 3)]

private theorem increasing675 : MostafaCompact.increasing (vertices675.toList.map (vertexKey code675)) = true := Eq.refl true

private theorem verticesChecked675 : (letI := codeOrder code675; vertexVector code675.Vertex) = vertices675 :=
  vertexVector_of_increasing code675 vertices675 increasing675

private theorem edgesChecked675 : ((orderedEdges code675) == edges675) = true := Eq.refl true

private theorem adjRaw675 : ((predecessorsFrom code675 vertices675 edges675).toList == adj675.toList) = true := Eq.refl true

private theorem adjChecked675 : (letI := codeOrder code675; indexedPredecessors code675.graph) = adj675 := by
  rw [← predecessorsFrom_eq, verticesChecked675, beq_iff_eq.mp edgesChecked675]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw675)

private theorem serial675 : serialCode code675 = [16, 288, 305, 560, 565] := Eq.refl [16, 288, 305, 560, 565]

private theorem decoded675 : decodeKey 4 [16, 288, 305, 560, 565] = some code675 := by
  rw [← serial675]
  exact decodeKey_serial code675 (by decide) (by decide +kernel)

private def code676 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 1, 4].get⟩

private def adj676 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 5, 6], [4, 5, 9], [1, 3], [2, 3], [2, 7], [6, 8], [7, 9], [3, 8]]

private def witness676 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled676 : Vector Nat 10 := #v[0, 21, 23, 19, 10, 6, 13, 8, 7, 11]

private theorem bfs676 : bfsCheck 10 (adjData adj676) (witnessData witness676) = true := Eq.refl true

private theorem scores676 : scoresCheck 10 2 (witnessData witness676) scaled676.toList = true := Eq.refl true

private theorem margin676 : marginCheck 10 (adjData adj676) scaled676.toList = true := Eq.refl true

private def vertices676 : Vector code676.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code676.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code676.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code676.extra 4))⟩]

private def edges676 : List (code676.Vertex × code676.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code676.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code676.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code676.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code676.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code676.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code676.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code676.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code676.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inl 3)]

private theorem increasing676 : MostafaCompact.increasing (vertices676.toList.map (vertexKey code676)) = true := Eq.refl true

private theorem verticesChecked676 : (letI := codeOrder code676; vertexVector code676.Vertex) = vertices676 :=
  vertexVector_of_increasing code676 vertices676 increasing676

private theorem edgesChecked676 : ((orderedEdges code676) == edges676) = true := Eq.refl true

private theorem adjRaw676 : ((predecessorsFrom code676 vertices676 edges676).toList == adj676.toList) = true := Eq.refl true

private theorem adjChecked676 : (letI := codeOrder code676; indexedPredecessors code676.graph) = adj676 := by
  rw [← predecessorsFrom_eq, verticesChecked676, beq_iff_eq.mp edgesChecked676]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw676)

private theorem serial676 : serialCode code676 = [16, 288, 305, 561, 564] := Eq.refl [16, 288, 305, 561, 564]

private theorem decoded676 : decodeKey 4 [16, 288, 305, 561, 564] = some code676 := by
  rw [← serial676]
  exact decodeKey_serial code676 (by decide) (by decide +kernel)

private def code677 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 2, 3].get⟩

private def adj677 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 6, 9], [1, 3], [2, 6], [3, 5], [2, 8], [7, 9], [3, 8]]

private def witness677 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled677 : Vector Nat 10 := #v[0, 22, 23, 19, 11, 7, 6, 10, 6, 8]

private theorem bfs677 : bfsCheck 10 (adjData adj677) (witnessData witness677) = true := Eq.refl true

private theorem scores677 : scoresCheck 10 2 (witnessData witness677) scaled677.toList = true := Eq.refl true

private theorem margin677 : marginCheck 10 (adjData adj677) scaled677.toList = true := Eq.refl true

private def vertices677 : Vector code677.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code677.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code677.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code677.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code677.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code677.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code677.extra 4))⟩]

private def edges677 : List (code677.Vertex × code677.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code677.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code677.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code677.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code677.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code677.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code677.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code677.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code677.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code677.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code677.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code677.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code677.extra 4))⟩, Sum.inl 3)]

private theorem increasing677 : MostafaCompact.increasing (vertices677.toList.map (vertexKey code677)) = true := Eq.refl true

private theorem verticesChecked677 : (letI := codeOrder code677; vertexVector code677.Vertex) = vertices677 :=
  vertexVector_of_increasing code677 vertices677 increasing677

private theorem edgesChecked677 : ((orderedEdges code677) == edges677) = true := Eq.refl true

private theorem adjRaw677 : ((predecessorsFrom code677 vertices677 edges677).toList == adj677.toList) = true := Eq.refl true

private theorem adjChecked677 : (letI := codeOrder code677; indexedPredecessors code677.graph) = adj677 := by
  rw [← predecessorsFrom_eq, verticesChecked677, beq_iff_eq.mp edgesChecked677]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw677)

private theorem serial677 : serialCode code677 = [16, 288, 305, 562, 563] := Eq.refl [16, 288, 305, 562, 563]

private theorem decoded677 : decodeKey 4 [16, 288, 305, 562, 563] = some code677 := by
  rw [← serial677]
  exact decodeKey_serial code677 (by decide) (by decide +kernel)

private def code678 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 0, 4].get⟩

private def adj678 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 5, 9], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [3, 8]]

private def witness678 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled678 : Vector Nat 10 := #v[0, 22, 31, 24, 4, 6, 13, 6, 5, 11]

private theorem bfs678 : bfsCheck 10 (adjData adj678) (witnessData witness678) = true := Eq.refl true

private theorem scores678 : scoresCheck 10 2 (witnessData witness678) scaled678.toList = true := Eq.refl true

private theorem margin678 : marginCheck 10 (adjData adj678) scaled678.toList = true := Eq.refl true

private def vertices678 : Vector code678.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code678.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code678.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code678.extra 4))⟩]

private def edges678 : List (code678.Vertex × code678.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code678.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code678.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code678.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code678.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code678.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code678.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code678.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code678.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inl 3)]

private theorem increasing678 : MostafaCompact.increasing (vertices678.toList.map (vertexKey code678)) = true := Eq.refl true

private theorem verticesChecked678 : (letI := codeOrder code678; vertexVector code678.Vertex) = vertices678 :=
  vertexVector_of_increasing code678 vertices678 increasing678

private theorem edgesChecked678 : ((orderedEdges code678) == edges678) = true := Eq.refl true

private theorem adjRaw678 : ((predecessorsFrom code678 vertices678 edges678).toList == adj678.toList) = true := Eq.refl true

private theorem adjChecked678 : (letI := codeOrder code678; indexedPredecessors code678.graph) = adj678 := by
  rw [← predecessorsFrom_eq, verticesChecked678, beq_iff_eq.mp edgesChecked678]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw678)

private theorem serial678 : serialCode code678 = [16, 288, 306, 560, 564] := Eq.refl [16, 288, 306, 560, 564]

private theorem decoded678 : decodeKey 4 [16, 288, 306, 560, 564] = some code678 := by
  rw [← serial678]
  exact decodeKey_serial code678 (by decide) (by decide +kernel)

private def code679 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 1, 3].get⟩

private def adj679 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 6, 7], [5, 6, 9], [1, 5], [3, 4], [2, 3], [2, 8], [7, 9], [3, 8]]

private def witness679 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 3), (4, 3), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled679 : Vector Nat 10 := #v[0, 71, 78, 57, 27, 28, 27, 31, 18, 23]

private theorem bfs679 : bfsCheck 10 (adjData adj679) (witnessData witness679) = true := Eq.refl true

private theorem scores679 : scoresCheck 10 6 (witnessData witness679) scaled679.toList = true := Eq.refl true

private theorem margin679 : marginCheck 10 (adjData adj679) scaled679.toList = true := Eq.refl true

private def vertices679 : Vector code679.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code679.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code679.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code679.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code679.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code679.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code679.extra 4))⟩]

private def edges679 : List (code679.Vertex × code679.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code679.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code679.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code679.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code679.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code679.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code679.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code679.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code679.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code679.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code679.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code679.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code679.extra 4))⟩, Sum.inl 3)]

private theorem increasing679 : MostafaCompact.increasing (vertices679.toList.map (vertexKey code679)) = true := Eq.refl true

private theorem verticesChecked679 : (letI := codeOrder code679; vertexVector code679.Vertex) = vertices679 :=
  vertexVector_of_increasing code679 vertices679 increasing679

private theorem edgesChecked679 : ((orderedEdges code679) == edges679) = true := Eq.refl true

private theorem adjRaw679 : ((predecessorsFrom code679 vertices679 edges679).toList == adj679.toList) = true := Eq.refl true

private theorem adjChecked679 : (letI := codeOrder code679; indexedPredecessors code679.graph) = adj679 := by
  rw [← predecessorsFrom_eq, verticesChecked679, beq_iff_eq.mp edgesChecked679]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw679)

private theorem serial679 : serialCode code679 = [16, 288, 306, 561, 563] := Eq.refl [16, 288, 306, 561, 563]

private theorem decoded679 : decodeKey 4 [16, 288, 306, 561, 563] = some code679 := by
  rw [← serial679]
  exact decodeKey_serial code679 (by decide) (by decide +kernel)

private def code680 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 2, 2].get⟩

private def adj680 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 7, 9], [1, 5], [3, 4], [2, 7], [3, 6], [2, 9], [3, 8]]

private def witness680 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled680 : Vector Nat 10 := #v[0, 24, 24, 16, 10, 10, 8, 6, 8, 6]

private theorem bfs680 : bfsCheck 10 (adjData adj680) (witnessData witness680) = true := Eq.refl true

private theorem scores680 : scoresCheck 10 2 (witnessData witness680) scaled680.toList = true := Eq.refl true

private theorem margin680 : marginCheck 10 (adjData adj680) scaled680.toList = true := Eq.refl true

private def vertices680 : Vector code680.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code680.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code680.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code680.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code680.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code680.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code680.extra 4))⟩]

private def edges680 : List (code680.Vertex × code680.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code680.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code680.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code680.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code680.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code680.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code680.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code680.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code680.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code680.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code680.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code680.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code680.extra 4))⟩, Sum.inl 3)]

private theorem increasing680 : MostafaCompact.increasing (vertices680.toList.map (vertexKey code680)) = true := Eq.refl true

private theorem verticesChecked680 : (letI := codeOrder code680; vertexVector code680.Vertex) = vertices680 :=
  vertexVector_of_increasing code680 vertices680 increasing680

private theorem edgesChecked680 : ((orderedEdges code680) == edges680) = true := Eq.refl true

private theorem adjRaw680 : ((predecessorsFrom code680 vertices680 edges680).toList == adj680.toList) = true := Eq.refl true

private theorem adjChecked680 : (letI := codeOrder code680; indexedPredecessors code680.graph) = adj680 := by
  rw [← predecessorsFrom_eq, verticesChecked680, beq_iff_eq.mp edgesChecked680]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw680)

private theorem serial680 : serialCode code680 = [16, 288, 306, 562, 562] := Eq.refl [16, 288, 306, 562, 562]

private theorem decoded680 : decodeKey 4 [16, 288, 306, 562, 562] = some code680 := by
  rw [← serial680]
  exact decodeKey_serial code680 (by decide) (by decide +kernel)

private def code681 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 0, 3].get⟩

private def adj681 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 6, 9], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [3, 8]]

private def witness681 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled681 : Vector Nat 10 := #v[0, 26, 30, 24, 8, 6, 10, 8, 2, 6]

private theorem bfs681 : bfsCheck 10 (adjData adj681) (witnessData witness681) = true := Eq.refl true

private theorem scores681 : scoresCheck 10 2 (witnessData witness681) scaled681.toList = true := Eq.refl true

private theorem margin681 : marginCheck 10 (adjData adj681) scaled681.toList = true := Eq.refl true

private def vertices681 : Vector code681.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code681.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code681.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code681.extra 4))⟩]

private def edges681 : List (code681.Vertex × code681.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code681.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code681.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code681.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code681.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code681.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code681.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code681.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code681.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code681.extra 4))⟩, Sum.inl 3)]

private theorem increasing681 : MostafaCompact.increasing (vertices681.toList.map (vertexKey code681)) = true := Eq.refl true

private theorem verticesChecked681 : (letI := codeOrder code681; vertexVector code681.Vertex) = vertices681 :=
  vertexVector_of_increasing code681 vertices681 increasing681

private theorem edgesChecked681 : ((orderedEdges code681) == edges681) = true := Eq.refl true

private theorem adjRaw681 : ((predecessorsFrom code681 vertices681 edges681).toList == adj681.toList) = true := Eq.refl true

private theorem adjChecked681 : (letI := codeOrder code681; indexedPredecessors code681.graph) = adj681 := by
  rw [← predecessorsFrom_eq, verticesChecked681, beq_iff_eq.mp edgesChecked681]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw681)

private theorem serial681 : serialCode code681 = [16, 288, 307, 560, 563] := Eq.refl [16, 288, 307, 560, 563]

private theorem decoded681 : decodeKey 4 [16, 288, 307, 560, 563] = some code681 := by
  rw [← serial681]
  exact decodeKey_serial code681 (by decide) (by decide +kernel)

private def code682 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 1, 2].get⟩

private def adj682 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 7, 8], [6, 7, 9], [1, 5], [4, 6], [3, 5], [2, 3], [2, 9], [3, 8]]

private def witness682 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled682 : Vector Nat 10 := #v[0, 26, 24, 16, 11, 9, 10, 8, 7, 5]

private theorem bfs682 : bfsCheck 10 (adjData adj682) (witnessData witness682) = true := Eq.refl true

private theorem scores682 : scoresCheck 10 2 (witnessData witness682) scaled682.toList = true := Eq.refl true

private theorem margin682 : marginCheck 10 (adjData adj682) scaled682.toList = true := Eq.refl true

private def vertices682 : Vector code682.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code682.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code682.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code682.extra 4))⟩]

private def edges682 : List (code682.Vertex × code682.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code682.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code682.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code682.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code682.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code682.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code682.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code682.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code682.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code682.extra 4))⟩, Sum.inl 3)]

private theorem increasing682 : MostafaCompact.increasing (vertices682.toList.map (vertexKey code682)) = true := Eq.refl true

private theorem verticesChecked682 : (letI := codeOrder code682; vertexVector code682.Vertex) = vertices682 :=
  vertexVector_of_increasing code682 vertices682 increasing682

private theorem edgesChecked682 : ((orderedEdges code682) == edges682) = true := Eq.refl true

private theorem adjRaw682 : ((predecessorsFrom code682 vertices682 edges682).toList == adj682.toList) = true := Eq.refl true

private theorem adjChecked682 : (letI := codeOrder code682; indexedPredecessors code682.graph) = adj682 := by
  rw [← predecessorsFrom_eq, verticesChecked682, beq_iff_eq.mp edgesChecked682]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw682)

private theorem serial682 : serialCode code682 = [16, 288, 307, 561, 562] := Eq.refl [16, 288, 307, 561, 562]

private theorem decoded682 : decodeKey 4 [16, 288, 307, 561, 562] = some code682 := by
  rw [← serial682]
  exact decodeKey_serial code682 (by decide) (by decide +kernel)

private def code683 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 0, 2].get⟩

private def adj683 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 7, 9], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [3, 8]]

private def witness683 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled683 : Vector Nat 10 := #v[0, 28, 27, 22, 12, 8, 8, 12, 4, 3]

private theorem bfs683 : bfsCheck 10 (adjData adj683) (witnessData witness683) = true := Eq.refl true

private theorem scores683 : scoresCheck 10 2 (witnessData witness683) scaled683.toList = true := Eq.refl true

private theorem margin683 : marginCheck 10 (adjData adj683) scaled683.toList = true := Eq.refl true

private def vertices683 : Vector code683.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code683.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code683.extra 4))⟩]

private def edges683 : List (code683.Vertex × code683.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code683.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code683.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code683.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code683.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code683.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code683.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code683.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code683.extra 4))⟩, Sum.inl 3)]

private theorem increasing683 : MostafaCompact.increasing (vertices683.toList.map (vertexKey code683)) = true := Eq.refl true

private theorem verticesChecked683 : (letI := codeOrder code683; vertexVector code683.Vertex) = vertices683 :=
  vertexVector_of_increasing code683 vertices683 increasing683

private theorem edgesChecked683 : ((orderedEdges code683) == edges683) = true := Eq.refl true

private theorem adjRaw683 : ((predecessorsFrom code683 vertices683 edges683).toList == adj683.toList) = true := Eq.refl true

private theorem adjChecked683 : (letI := codeOrder code683; indexedPredecessors code683.graph) = adj683 := by
  rw [← predecessorsFrom_eq, verticesChecked683, beq_iff_eq.mp edgesChecked683]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw683)

private theorem serial683 : serialCode code683 = [16, 288, 308, 560, 562] := Eq.refl [16, 288, 308, 560, 562]

private theorem decoded683 : decodeKey 4 [16, 288, 308, 560, 562] = some code683 := by
  rw [← serial683]
  exact decodeKey_serial code683 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 672).take 12 = [[16, 288, 304, 561, 565], [16, 288, 304, 562, 564], [16, 288, 304, 563, 563], [16, 288, 305, 560, 565], [16, 288, 305, 561, 564], [16, 288, 305, 562, 563], [16, 288, 306, 560, 564], [16, 288, 306, 561, 563], [16, 288, 306, 562, 562], [16, 288, 307, 560, 563], [16, 288, 307, 561, 562], [16, 288, 308, 560, 562]] :=
  Eq.refl [[16, 288, 304, 561, 565], [16, 288, 304, 562, 564], [16, 288, 304, 563, 563], [16, 288, 305, 560, 565], [16, 288, 305, 561, 564], [16, 288, 305, 562, 563], [16, 288, 306, 560, 564], [16, 288, 306, 561, 563], [16, 288, 306, 562, 562], [16, 288, 307, 560, 563], [16, 288, 307, 561, 562], [16, 288, 308, 560, 562]]

theorem slice672 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 672 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded672 (MostafaFinal.strict_of_compact code672 adj672 witness672
    scaled672 6 adjChecked672.symm bfs672 scores672 margin672)
  (scoresOn_cons decoded673 (MostafaFinal.strict_of_compact code673 adj673 witness673
    scaled673 2 adjChecked673.symm bfs673 scores673 margin673)
  (scoresOn_cons decoded674 (MostafaFinal.strict_of_compact code674 adj674 witness674
    scaled674 6 adjChecked674.symm bfs674 scores674 margin674)
  (scoresOn_cons decoded675 (MostafaFinal.strict_of_compact code675 adj675 witness675
    scaled675 2 adjChecked675.symm bfs675 scores675 margin675)
  (scoresOn_cons decoded676 (MostafaFinal.strict_of_compact code676 adj676 witness676
    scaled676 2 adjChecked676.symm bfs676 scores676 margin676)
  (scoresOn_cons decoded677 (MostafaFinal.strict_of_compact code677 adj677 witness677
    scaled677 2 adjChecked677.symm bfs677 scores677 margin677)
  (scoresOn_cons decoded678 (MostafaFinal.strict_of_compact code678 adj678 witness678
    scaled678 2 adjChecked678.symm bfs678 scores678 margin678)
  (scoresOn_cons decoded679 (MostafaFinal.strict_of_compact code679 adj679 witness679
    scaled679 6 adjChecked679.symm bfs679 scores679 margin679)
  (scoresOn_cons decoded680 (MostafaFinal.strict_of_compact code680 adj680 witness680
    scaled680 2 adjChecked680.symm bfs680 scores680 margin680)
  (scoresOn_cons decoded681 (MostafaFinal.strict_of_compact code681 adj681 witness681
    scaled681 2 adjChecked681.symm bfs681 scores681 margin681)
  (scoresOn_cons decoded682 (MostafaFinal.strict_of_compact code682 adj682 witness682
    scaled682 2 adjChecked682.symm bfs682 scores682 margin682)
  (scoresOn_cons decoded683 (MostafaFinal.strict_of_compact code683 adj683 witness683
    scaled683 2 adjChecked683.symm bfs683 scores683 margin683)
  (scoresOn_nil 4)))))))))))))

end Orbit4At672N12
