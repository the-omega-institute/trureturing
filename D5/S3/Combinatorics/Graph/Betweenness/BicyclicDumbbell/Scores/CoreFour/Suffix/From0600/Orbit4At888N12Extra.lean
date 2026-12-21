/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At888N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 888 through 899. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At888N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code888 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 3, 4].get⟩

private def adj888 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 7, 11], [3, 6], [5, 7], [4, 6], [3, 9], [8, 10], [9, 11], [4, 10]]

private def witness888 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled888 : Vector Nat 12 := #v[0, 20, 46, 37, 37, 11, 6, 11, 16, 8, 8, 16]

private theorem bfs888 : bfsCheck 12 (adjData adj888) (witnessData witness888) = true := Eq.refl true

private theorem scores888 : scoresCheck 12 2 (witnessData witness888) scaled888.toList = true := Eq.refl true

private theorem margin888 : marginCheck 12 (adjData adj888) scaled888.toList = true := Eq.refl true

private def vertices888 : Vector code888.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code888.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code888.extra 4))⟩]

private def edges888 : List (code888.Vertex × code888.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code888.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code888.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code888.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code888.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code888.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code888.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code888.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code888.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code888.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inl 3)]

private theorem increasing888 : MostafaCompact.increasing (vertices888.toList.map (vertexKey code888)) = true := Eq.refl true

private theorem verticesChecked888 : (letI := codeOrder code888; vertexVector code888.Vertex) = vertices888 :=
  vertexVector_of_increasing code888 vertices888 increasing888

private theorem edgesChecked888 : ((orderedEdges code888) == edges888) = true := Eq.refl true

private theorem adjRaw888 : ((predecessorsFrom code888 vertices888 edges888).toList == adj888.toList) = true := Eq.refl true

private theorem adjChecked888 : (letI := codeOrder code888; indexedPredecessors code888.graph) = adj888 := by
  rw [← predecessorsFrom_eq, verticesChecked888, beq_iff_eq.mp edgesChecked888]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw888)

private theorem serial888 : serialCode code888 = [17, 288, 304, 563, 564] := Eq.refl [17, 288, 304, 563, 564]

private theorem decoded888 : decodeKey 4 [17, 288, 304, 563, 564] = some code888 := by
  rw [← serial888]
  exact decodeKey_serial code888 (by decide) (by decide +kernel)

private def code889 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 0, 6].get⟩

private def adj889 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 5, 11], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness889 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 2), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 3), (6, 3), (5, 3), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled889 : Vector Nat 12 := #v[0, 60, 119, 136, 106, 33, 79, 55, 33, 29, 47, 71]

private theorem bfs889 : bfsCheck 12 (adjData adj889) (witnessData witness889) = true := Eq.refl true

private theorem scores889 : scoresCheck 12 6 (witnessData witness889) scaled889.toList = true := Eq.refl true

private theorem margin889 : marginCheck 12 (adjData adj889) scaled889.toList = true := Eq.refl true

private def vertices889 : Vector code889.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code889.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code889.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code889.extra 4))⟩]

private def edges889 : List (code889.Vertex × code889.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code889.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code889.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code889.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code889.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inl 3)]

private theorem increasing889 : MostafaCompact.increasing (vertices889.toList.map (vertexKey code889)) = true := Eq.refl true

private theorem verticesChecked889 : (letI := codeOrder code889; vertexVector code889.Vertex) = vertices889 :=
  vertexVector_of_increasing code889 vertices889 increasing889

private theorem edgesChecked889 : ((orderedEdges code889) == edges889) = true := Eq.refl true

private theorem adjRaw889 : ((predecessorsFrom code889 vertices889 edges889).toList == adj889.toList) = true := Eq.refl true

private theorem adjChecked889 : (letI := codeOrder code889; indexedPredecessors code889.graph) = adj889 := by
  rw [← predecessorsFrom_eq, verticesChecked889, beq_iff_eq.mp edgesChecked889]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw889)

private theorem serial889 : serialCode code889 = [17, 288, 305, 560, 566] := Eq.refl [17, 288, 305, 560, 566]

private theorem decoded889 : decodeKey 4 [17, 288, 305, 560, 566] = some code889 := by
  rw [← serial889]
  exact decodeKey_serial code889 (by decide) (by decide +kernel)

private def code890 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 1, 5].get⟩

private def adj890 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [5, 6, 11], [2, 4], [3, 4], [3, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness890 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled890 : Vector Nat 12 := #v[0, 20, 42, 37, 29, 18, 9, 23, 15, 9, 11, 19]

private theorem bfs890 : bfsCheck 12 (adjData adj890) (witnessData witness890) = true := Eq.refl true

private theorem scores890 : scoresCheck 12 2 (witnessData witness890) scaled890.toList = true := Eq.refl true

private theorem margin890 : marginCheck 12 (adjData adj890) scaled890.toList = true := Eq.refl true

private def vertices890 : Vector code890.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code890.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code890.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code890.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code890.extra 4))⟩]

private def edges890 : List (code890.Vertex × code890.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code890.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code890.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code890.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code890.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code890.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code890.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code890.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code890.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code890.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code890.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code890.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inl 3)]

private theorem increasing890 : MostafaCompact.increasing (vertices890.toList.map (vertexKey code890)) = true := Eq.refl true

private theorem verticesChecked890 : (letI := codeOrder code890; vertexVector code890.Vertex) = vertices890 :=
  vertexVector_of_increasing code890 vertices890 increasing890

private theorem edgesChecked890 : ((orderedEdges code890) == edges890) = true := Eq.refl true

private theorem adjRaw890 : ((predecessorsFrom code890 vertices890 edges890).toList == adj890.toList) = true := Eq.refl true

private theorem adjChecked890 : (letI := codeOrder code890; indexedPredecessors code890.graph) = adj890 := by
  rw [← predecessorsFrom_eq, verticesChecked890, beq_iff_eq.mp edgesChecked890]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw890)

private theorem serial890 : serialCode code890 = [17, 288, 305, 561, 565] := Eq.refl [17, 288, 305, 561, 565]

private theorem decoded890 : decodeKey 4 [17, 288, 305, 561, 565] = some code890 := by
  rw [← serial890]
  exact decodeKey_serial code890 (by decide) (by decide +kernel)

private def code891 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 2, 4].get⟩

private def adj891 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 7, 11], [2, 4], [3, 7], [4, 6], [3, 9], [8, 10], [9, 11], [4, 10]]

private def witness891 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 3), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled891 : Vector Nat 12 := #v[0, 60, 133, 112, 88, 61, 31, 25, 56, 34, 28, 44]

private theorem bfs891 : bfsCheck 12 (adjData adj891) (witnessData witness891) = true := Eq.refl true

private theorem scores891 : scoresCheck 12 6 (witnessData witness891) scaled891.toList = true := Eq.refl true

private theorem margin891 : marginCheck 12 (adjData adj891) scaled891.toList = true := Eq.refl true

private def vertices891 : Vector code891.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code891.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code891.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code891.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code891.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code891.extra 4))⟩]

private def edges891 : List (code891.Vertex × code891.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code891.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code891.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code891.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code891.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code891.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code891.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code891.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code891.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code891.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code891.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code891.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code891.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inl 3)]

private theorem increasing891 : MostafaCompact.increasing (vertices891.toList.map (vertexKey code891)) = true := Eq.refl true

private theorem verticesChecked891 : (letI := codeOrder code891; vertexVector code891.Vertex) = vertices891 :=
  vertexVector_of_increasing code891 vertices891 increasing891

private theorem edgesChecked891 : ((orderedEdges code891) == edges891) = true := Eq.refl true

private theorem adjRaw891 : ((predecessorsFrom code891 vertices891 edges891).toList == adj891.toList) = true := Eq.refl true

private theorem adjChecked891 : (letI := codeOrder code891; indexedPredecessors code891.graph) = adj891 := by
  rw [← predecessorsFrom_eq, verticesChecked891, beq_iff_eq.mp edgesChecked891]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw891)

private theorem serial891 : serialCode code891 = [17, 288, 305, 562, 564] := Eq.refl [17, 288, 305, 562, 564]

private theorem decoded891 : decodeKey 4 [17, 288, 305, 562, 564] = some code891 := by
  rw [← serial891]
  exact decodeKey_serial code891 (by decide) (by decide +kernel)

private def code892 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 3, 3].get⟩

private def adj892 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 9], [5, 8, 11], [2, 4], [3, 7], [6, 8], [4, 7], [3, 10], [9, 11], [4, 10]]

private def witness892 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled892 : Vector Nat 12 := #v[0, 20, 44, 37, 29, 20, 14, 8, 10, 14, 8, 10]

private theorem bfs892 : bfsCheck 12 (adjData adj892) (witnessData witness892) = true := Eq.refl true

private theorem scores892 : scoresCheck 12 2 (witnessData witness892) scaled892.toList = true := Eq.refl true

private theorem margin892 : marginCheck 12 (adjData adj892) scaled892.toList = true := Eq.refl true

private def vertices892 : Vector code892.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code892.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code892.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code892.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code892.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code892.extra 4))⟩]

private def edges892 : List (code892.Vertex × code892.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code892.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code892.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code892.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code892.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code892.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code892.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code892.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code892.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code892.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code892.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code892.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code892.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code892.extra 4))⟩, Sum.inl 3)]

private theorem increasing892 : MostafaCompact.increasing (vertices892.toList.map (vertexKey code892)) = true := Eq.refl true

private theorem verticesChecked892 : (letI := codeOrder code892; vertexVector code892.Vertex) = vertices892 :=
  vertexVector_of_increasing code892 vertices892 increasing892

private theorem edgesChecked892 : ((orderedEdges code892) == edges892) = true := Eq.refl true

private theorem adjRaw892 : ((predecessorsFrom code892 vertices892 edges892).toList == adj892.toList) = true := Eq.refl true

private theorem adjChecked892 : (letI := codeOrder code892; indexedPredecessors code892.graph) = adj892 := by
  rw [← predecessorsFrom_eq, verticesChecked892, beq_iff_eq.mp edgesChecked892]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw892)

private theorem serial892 : serialCode code892 = [17, 288, 305, 563, 563] := Eq.refl [17, 288, 305, 563, 563]

private theorem decoded892 : decodeKey 4 [17, 288, 305, 563, 563] = some code892 := by
  rw [← serial892]
  exact decodeKey_serial code892 (by decide) (by decide +kernel)

private def code893 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 0, 5].get⟩

private def adj893 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 6, 11], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness893 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled893 : Vector Nat 12 := #v[0, 20, 43, 51, 35, 6, 7, 23, 13, 6, 9, 19]

private theorem bfs893 : bfsCheck 12 (adjData adj893) (witnessData witness893) = true := Eq.refl true

private theorem scores893 : scoresCheck 12 2 (witnessData witness893) scaled893.toList = true := Eq.refl true

private theorem margin893 : marginCheck 12 (adjData adj893) scaled893.toList = true := Eq.refl true

private def vertices893 : Vector code893.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code893.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code893.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code893.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code893.extra 4))⟩]

private def edges893 : List (code893.Vertex × code893.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code893.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code893.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code893.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code893.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code893.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code893.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code893.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code893.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code893.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code893.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code893.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inl 3)]

private theorem increasing893 : MostafaCompact.increasing (vertices893.toList.map (vertexKey code893)) = true := Eq.refl true

private theorem verticesChecked893 : (letI := codeOrder code893; vertexVector code893.Vertex) = vertices893 :=
  vertexVector_of_increasing code893 vertices893 increasing893

private theorem edgesChecked893 : ((orderedEdges code893) == edges893) = true := Eq.refl true

private theorem adjRaw893 : ((predecessorsFrom code893 vertices893 edges893).toList == adj893.toList) = true := Eq.refl true

private theorem adjChecked893 : (letI := codeOrder code893; indexedPredecessors code893.graph) = adj893 := by
  rw [← predecessorsFrom_eq, verticesChecked893, beq_iff_eq.mp edgesChecked893]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw893)

private theorem serial893 : serialCode code893 = [17, 288, 306, 560, 565] := Eq.refl [17, 288, 306, 560, 565]

private theorem decoded893 : decodeKey 4 [17, 288, 306, 560, 565] = some code893 := by
  rw [← serial893]
  exact decodeKey_serial code893 (by decide) (by decide +kernel)

private def code894 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 1, 4].get⟩

private def adj894 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [6, 7, 11], [2, 6], [4, 5], [3, 4], [3, 9], [8, 10], [9, 11], [4, 10]]

private def witness894 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled894 : Vector Nat 12 := #v[0, 20, 45, 43, 27, 14, 13, 14, 20, 12, 8, 12]

private theorem bfs894 : bfsCheck 12 (adjData adj894) (witnessData witness894) = true := Eq.refl true

private theorem scores894 : scoresCheck 12 2 (witnessData witness894) scaled894.toList = true := Eq.refl true

private theorem margin894 : marginCheck 12 (adjData adj894) scaled894.toList = true := Eq.refl true

private def vertices894 : Vector code894.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code894.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code894.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code894.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code894.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code894.extra 4))⟩]

private def edges894 : List (code894.Vertex × code894.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code894.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code894.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code894.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code894.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code894.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code894.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code894.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code894.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code894.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code894.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code894.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code894.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inl 3)]

private theorem increasing894 : MostafaCompact.increasing (vertices894.toList.map (vertexKey code894)) = true := Eq.refl true

private theorem verticesChecked894 : (letI := codeOrder code894; vertexVector code894.Vertex) = vertices894 :=
  vertexVector_of_increasing code894 vertices894 increasing894

private theorem edgesChecked894 : ((orderedEdges code894) == edges894) = true := Eq.refl true

private theorem adjRaw894 : ((predecessorsFrom code894 vertices894 edges894).toList == adj894.toList) = true := Eq.refl true

private theorem adjChecked894 : (letI := codeOrder code894; indexedPredecessors code894.graph) = adj894 := by
  rw [← predecessorsFrom_eq, verticesChecked894, beq_iff_eq.mp edgesChecked894]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw894)

private theorem serial894 : serialCode code894 = [17, 288, 306, 561, 564] := Eq.refl [17, 288, 306, 561, 564]

private theorem decoded894 : decodeKey 4 [17, 288, 306, 561, 564] = some code894 := by
  rw [← serial894]
  exact decodeKey_serial code894 (by decide) (by decide +kernel)

private def code895 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 2, 3].get⟩

private def adj895 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 8, 11], [2, 6], [4, 5], [3, 8], [4, 7], [3, 10], [9, 11], [4, 10]]

private def witness895 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled895 : Vector Nat 12 := #v[0, 20, 46, 39, 23, 18, 16, 12, 8, 16, 10, 10]

private theorem bfs895 : bfsCheck 12 (adjData adj895) (witnessData witness895) = true := Eq.refl true

private theorem scores895 : scoresCheck 12 2 (witnessData witness895) scaled895.toList = true := Eq.refl true

private theorem margin895 : marginCheck 12 (adjData adj895) scaled895.toList = true := Eq.refl true

private def vertices895 : Vector code895.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code895.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code895.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code895.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code895.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code895.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code895.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code895.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code895.extra 4))⟩]

private def edges895 : List (code895.Vertex × code895.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code895.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code895.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code895.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code895.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code895.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code895.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code895.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code895.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code895.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code895.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code895.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code895.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code895.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code895.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code895.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code895.extra 4))⟩, Sum.inl 3)]

private theorem increasing895 : MostafaCompact.increasing (vertices895.toList.map (vertexKey code895)) = true := Eq.refl true

private theorem verticesChecked895 : (letI := codeOrder code895; vertexVector code895.Vertex) = vertices895 :=
  vertexVector_of_increasing code895 vertices895 increasing895

private theorem edgesChecked895 : ((orderedEdges code895) == edges895) = true := Eq.refl true

private theorem adjRaw895 : ((predecessorsFrom code895 vertices895 edges895).toList == adj895.toList) = true := Eq.refl true

private theorem adjChecked895 : (letI := codeOrder code895; indexedPredecessors code895.graph) = adj895 := by
  rw [← predecessorsFrom_eq, verticesChecked895, beq_iff_eq.mp edgesChecked895]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw895)

private theorem serial895 : serialCode code895 = [17, 288, 306, 562, 563] := Eq.refl [17, 288, 306, 562, 563]

private theorem decoded895 : decodeKey 4 [17, 288, 306, 562, 563] = some code895 := by
  rw [← serial895]
  exact decodeKey_serial code895 (by decide) (by decide +kernel)

private def code896 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 0, 4].get⟩

private def adj896 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 7, 11], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [9, 11], [4, 10]]

private def witness896 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled896 : Vector Nat 12 := #v[0, 60, 144, 152, 110, 35, 23, 36, 54, 23, 17, 42]

private theorem bfs896 : bfsCheck 12 (adjData adj896) (witnessData witness896) = true := Eq.refl true

private theorem scores896 : scoresCheck 12 6 (witnessData witness896) scaled896.toList = true := Eq.refl true

private theorem margin896 : marginCheck 12 (adjData adj896) scaled896.toList = true := Eq.refl true

private def vertices896 : Vector code896.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code896.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code896.extra 4))⟩]

private def edges896 : List (code896.Vertex × code896.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code896.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code896.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code896.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code896.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code896.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code896.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code896.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code896.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code896.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inl 3)]

private theorem increasing896 : MostafaCompact.increasing (vertices896.toList.map (vertexKey code896)) = true := Eq.refl true

private theorem verticesChecked896 : (letI := codeOrder code896; vertexVector code896.Vertex) = vertices896 :=
  vertexVector_of_increasing code896 vertices896 increasing896

private theorem edgesChecked896 : ((orderedEdges code896) == edges896) = true := Eq.refl true

private theorem adjRaw896 : ((predecessorsFrom code896 vertices896 edges896).toList == adj896.toList) = true := Eq.refl true

private theorem adjChecked896 : (letI := codeOrder code896; indexedPredecessors code896.graph) = adj896 := by
  rw [← predecessorsFrom_eq, verticesChecked896, beq_iff_eq.mp edgesChecked896]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw896)

private theorem serial896 : serialCode code896 = [17, 288, 307, 560, 564] := Eq.refl [17, 288, 307, 560, 564]

private theorem decoded896 : decodeKey 4 [17, 288, 307, 560, 564] = some code896 := by
  rw [← serial896]
  exact decodeKey_serial code896 (by decide) (by decide +kernel)

private def code897 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 1, 3].get⟩

private def adj897 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [7, 8, 11], [2, 6], [5, 7], [4, 6], [3, 4], [3, 10], [9, 11], [4, 10]]

private def witness897 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled897 : Vector Nat 12 := #v[0, 20, 48, 43, 25, 16, 12, 12, 16, 15, 8, 9]

private theorem bfs897 : bfsCheck 12 (adjData adj897) (witnessData witness897) = true := Eq.refl true

private theorem scores897 : scoresCheck 12 2 (witnessData witness897) scaled897.toList = true := Eq.refl true

private theorem margin897 : marginCheck 12 (adjData adj897) scaled897.toList = true := Eq.refl true

private def vertices897 : Vector code897.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code897.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code897.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code897.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code897.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code897.extra 4))⟩]

private def edges897 : List (code897.Vertex × code897.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code897.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code897.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code897.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code897.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code897.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code897.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code897.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code897.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code897.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code897.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code897.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code897.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code897.extra 4))⟩, Sum.inl 3)]

private theorem increasing897 : MostafaCompact.increasing (vertices897.toList.map (vertexKey code897)) = true := Eq.refl true

private theorem verticesChecked897 : (letI := codeOrder code897; vertexVector code897.Vertex) = vertices897 :=
  vertexVector_of_increasing code897 vertices897 increasing897

private theorem edgesChecked897 : ((orderedEdges code897) == edges897) = true := Eq.refl true

private theorem adjRaw897 : ((predecessorsFrom code897 vertices897 edges897).toList == adj897.toList) = true := Eq.refl true

private theorem adjChecked897 : (letI := codeOrder code897; indexedPredecessors code897.graph) = adj897 := by
  rw [← predecessorsFrom_eq, verticesChecked897, beq_iff_eq.mp edgesChecked897]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw897)

private theorem serial897 : serialCode code897 = [17, 288, 307, 561, 563] := Eq.refl [17, 288, 307, 561, 563]

private theorem decoded897 : decodeKey 4 [17, 288, 307, 561, 563] = some code897 := by
  rw [← serial897]
  exact decodeKey_serial code897 (by decide) (by decide +kernel)

private def code898 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 2, 2].get⟩

private def adj898 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 10], [7, 9, 11], [2, 6], [5, 7], [4, 6], [3, 9], [4, 8], [3, 11], [4, 10]]

private def witness898 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 3), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 3), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(6, 3), (5, 3), (4, 3), (3, 2), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled898 : Vector Nat 12 := #v[0, 60, 146, 120, 64, 56, 44, 42, 41, 29, 41, 29]

private theorem bfs898 : bfsCheck 12 (adjData adj898) (witnessData witness898) = true := Eq.refl true

private theorem scores898 : scoresCheck 12 6 (witnessData witness898) scaled898.toList = true := Eq.refl true

private theorem margin898 : marginCheck 12 (adjData adj898) scaled898.toList = true := Eq.refl true

private def vertices898 : Vector code898.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code898.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code898.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code898.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code898.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code898.extra 4))⟩]

private def edges898 : List (code898.Vertex × code898.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code898.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code898.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code898.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code898.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code898.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code898.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code898.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code898.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code898.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code898.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code898.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code898.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code898.extra 4))⟩, Sum.inl 3)]

private theorem increasing898 : MostafaCompact.increasing (vertices898.toList.map (vertexKey code898)) = true := Eq.refl true

private theorem verticesChecked898 : (letI := codeOrder code898; vertexVector code898.Vertex) = vertices898 :=
  vertexVector_of_increasing code898 vertices898 increasing898

private theorem edgesChecked898 : ((orderedEdges code898) == edges898) = true := Eq.refl true

private theorem adjRaw898 : ((predecessorsFrom code898 vertices898 edges898).toList == adj898.toList) = true := Eq.refl true

private theorem adjChecked898 : (letI := codeOrder code898; indexedPredecessors code898.graph) = adj898 := by
  rw [← predecessorsFrom_eq, verticesChecked898, beq_iff_eq.mp edgesChecked898]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw898)

private theorem serial898 : serialCode code898 = [17, 288, 307, 562, 562] := Eq.refl [17, 288, 307, 562, 562]

private theorem decoded898 : decodeKey 4 [17, 288, 307, 562, 562] = some code898 := by
  rw [← serial898]
  exact decodeKey_serial code898 (by decide) (by decide +kernel)

private def code899 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 0, 3].get⟩

private def adj899 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 8, 11], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [9, 11], [4, 10]]

private def witness899 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled899 : Vector Nat 12 := #v[0, 20, 51, 47, 35, 17, 10, 9, 15, 11, 2, 7]

private theorem bfs899 : bfsCheck 12 (adjData adj899) (witnessData witness899) = true := Eq.refl true

private theorem scores899 : scoresCheck 12 2 (witnessData witness899) scaled899.toList = true := Eq.refl true

private theorem margin899 : marginCheck 12 (adjData adj899) scaled899.toList = true := Eq.refl true

private def vertices899 : Vector code899.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code899.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code899.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code899.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code899.extra 4))⟩]

private def edges899 : List (code899.Vertex × code899.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code899.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code899.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code899.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code899.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code899.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code899.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code899.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code899.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code899.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code899.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code899.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code899.extra 4))⟩, Sum.inl 3)]

private theorem increasing899 : MostafaCompact.increasing (vertices899.toList.map (vertexKey code899)) = true := Eq.refl true

private theorem verticesChecked899 : (letI := codeOrder code899; vertexVector code899.Vertex) = vertices899 :=
  vertexVector_of_increasing code899 vertices899 increasing899

private theorem edgesChecked899 : ((orderedEdges code899) == edges899) = true := Eq.refl true

private theorem adjRaw899 : ((predecessorsFrom code899 vertices899 edges899).toList == adj899.toList) = true := Eq.refl true

private theorem adjChecked899 : (letI := codeOrder code899; indexedPredecessors code899.graph) = adj899 := by
  rw [← predecessorsFrom_eq, verticesChecked899, beq_iff_eq.mp edgesChecked899]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw899)

private theorem serial899 : serialCode code899 = [17, 288, 308, 560, 563] := Eq.refl [17, 288, 308, 560, 563]

private theorem decoded899 : decodeKey 4 [17, 288, 308, 560, 563] = some code899 := by
  rw [← serial899]
  exact decodeKey_serial code899 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 888).take 12 = [[17, 288, 304, 563, 564], [17, 288, 305, 560, 566], [17, 288, 305, 561, 565], [17, 288, 305, 562, 564], [17, 288, 305, 563, 563], [17, 288, 306, 560, 565], [17, 288, 306, 561, 564], [17, 288, 306, 562, 563], [17, 288, 307, 560, 564], [17, 288, 307, 561, 563], [17, 288, 307, 562, 562], [17, 288, 308, 560, 563]] :=
  Eq.refl [[17, 288, 304, 563, 564], [17, 288, 305, 560, 566], [17, 288, 305, 561, 565], [17, 288, 305, 562, 564], [17, 288, 305, 563, 563], [17, 288, 306, 560, 565], [17, 288, 306, 561, 564], [17, 288, 306, 562, 563], [17, 288, 307, 560, 564], [17, 288, 307, 561, 563], [17, 288, 307, 562, 562], [17, 288, 308, 560, 563]]

theorem slice888 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 888 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded888 (MostafaFinal.strict_of_compact code888 adj888 witness888
    scaled888 2 adjChecked888.symm bfs888 scores888 margin888)
  (scoresOn_cons decoded889 (MostafaFinal.strict_of_compact code889 adj889 witness889
    scaled889 6 adjChecked889.symm bfs889 scores889 margin889)
  (scoresOn_cons decoded890 (MostafaFinal.strict_of_compact code890 adj890 witness890
    scaled890 2 adjChecked890.symm bfs890 scores890 margin890)
  (scoresOn_cons decoded891 (MostafaFinal.strict_of_compact code891 adj891 witness891
    scaled891 6 adjChecked891.symm bfs891 scores891 margin891)
  (scoresOn_cons decoded892 (MostafaFinal.strict_of_compact code892 adj892 witness892
    scaled892 2 adjChecked892.symm bfs892 scores892 margin892)
  (scoresOn_cons decoded893 (MostafaFinal.strict_of_compact code893 adj893 witness893
    scaled893 2 adjChecked893.symm bfs893 scores893 margin893)
  (scoresOn_cons decoded894 (MostafaFinal.strict_of_compact code894 adj894 witness894
    scaled894 2 adjChecked894.symm bfs894 scores894 margin894)
  (scoresOn_cons decoded895 (MostafaFinal.strict_of_compact code895 adj895 witness895
    scaled895 2 adjChecked895.symm bfs895 scores895 margin895)
  (scoresOn_cons decoded896 (MostafaFinal.strict_of_compact code896 adj896 witness896
    scaled896 6 adjChecked896.symm bfs896 scores896 margin896)
  (scoresOn_cons decoded897 (MostafaFinal.strict_of_compact code897 adj897 witness897
    scaled897 2 adjChecked897.symm bfs897 scores897 margin897)
  (scoresOn_cons decoded898 (MostafaFinal.strict_of_compact code898 adj898 witness898
    scaled898 6 adjChecked898.symm bfs898 scores898 margin898)
  (scoresOn_cons decoded899 (MostafaFinal.strict_of_compact code899 adj899 witness899
    scaled899 2 adjChecked899.symm bfs899 scores899 margin899)
  (scoresOn_nil 4)))))))))))))

end Orbit4At888N12Extra
